-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Node

/-!
# The controller: the transitions

What a controller does with the operations on the resource: as the DC, it takes the answer of the
scheduler (`begins`), orders what can be ordered (`drive`), takes the results (`matchResult`) and gives
up waiting (`timeUp`); as any node, it takes orders (`takeOrder`), begins or refuses them (`beginOrder`),
and records how they end (`operationEnds`). The data, and the scheduler, are in
`PcmkVerif.Model.Controld.Graph`. What becomes of an operation on the node, and how the record in the
CIB changes, is a matter of the cluster (`PcmkVerif.Model.Controld.Cluster`).

After each step of a controller, its transition goes on as far as it can (`drive`). Upstream that has a
trigger of its own (`trigger_graph`), and something else may come before it.

All this is only there where a controller has an `Engine`: in the explorations with a resource.
-/

namespace PcmkVerif.Model.Controld

open Design (State ActionName)
open Election (NodeId Reading)

/-- Change what a controller has for the transitions, if it has it.

upstream: none (access to the transition) -/
def Node.onEngine (n : Node) (f : Engine → Engine) : Node := { n with te := n.te.map f }

/-- Go on with what the controller is after a step, as a part of the same step.

upstream: none (one step of one node) -/
def Step.andThen (s : Step) (f : Node → Step) : Step :=
  let t := f s.n
  { n := t.n, out := s.out ++ t.out, marks := s.marks ++ t.marks }

/-! ## The results, on the DC -/

/-- The DC looks at a result. One that is named like an action of the transition that runs ends that
action, unless it has ended before. It counts as a failure if it is not the one expected of the action,
or the DC gave the action up. Then the transition is aborted, with a priority just above that of the
action. Any other result aborts it too, and so has the scheduler run again.

upstream: daemons/controld/controld_te_events.c:process_graph_event @ Pacemaker-2.1.11 -/
def matchResult (d : Done) (s : Step) : Step :=
  match s.n.te with
  | none => s
  | some e =>
    match if s.n.graph = .running then e.named d.order.name else none with
    | none => s.map (·.abort)
    | some a =>
      if a.confirmed then s else
        let failed := a.failed || d.outcome ≠ expected a.order.task
        let s := (s.map (·.onEngine (·.setAction d.order.name.action
          ({ · with confirmed := true, failed })))).emit (.counted d a.order)
        if failed then s.map (·.abort (a.priority + 1)) else s

/-- Whether the DC looks at the changes of the CIB: not while it elects or has nodes join, if no
transition runs.

upstream: daemons/controld/controld_te_callbacks.c:te_update_diff @ Pacemaker-2.1.11 -/
def Node.watches (n : Node) : Bool :=
  n.dc && match n.graph with
    | .gone => false
    | .running => true
    | .done => n.state = .idle || n.state = .transitionEngine || n.state = .policyEngine

/-- The time for the result of the action number `i` is up: it counts as failed, the transition is
aborted, and the DC records the failure in its CIB.

upstream: daemons/controld/controld_te_callbacks.c:action_timer_callback @ Pacemaker-2.1.11 -/
def giveUp (i : Nat) (s : Step) : Step :=
  match s.n.te.bind (·.actions[i]?) with
  | none => s
  | some a =>
    if s.n.graph ≠ .running then s else
      ((s.map (·.onEngine (·.setAction i ({ · with confirmed := true, failed := true })))).map
        (·.abort)).emit (.gaveUp a.order)

/-! ## The orders, on the node -/

/-- Whether a controller refuses to carry out an operation in the state that it is in.

upstream: daemons/controld/controld_execd.c:should_nack_action @ Pacemaker-2.1.11 (without a
shutdown) -/
def Node.refuses (n : Node) (o : Order) : Bool :=
  o.task ≠ .stop && !(n.state = .notDc || n.state = .policyEngine || n.state = .transitionEngine)

/-- Send a result, which is not recorded, to whoever is the DC, and to the controller itself at once if it
is. With `early`, another DC takes it before it sees what this controller writes to the CIB after that.

upstream: daemons/controld/controld_execd.c:controld_ack_event_directly @ Pacemaker-2.1.11 -/
def tellDc (d : Done) (s : Step) (early : Bool := false) : Step :=
  if s.n.dc then matchResult d s else s.emit (if early then .direct d else .send none (.result d))

/-- Begin an operation, or refuse it. A refusal is not recorded but sent to the DC. Who ordered the operation
is not looked at.

upstream: daemons/controld/controld_execd.c:do_lrm_rsc_op @ Pacemaker-2.1.11 (and
`controld_ack_event_directly`; daemons/controld/controld_cib.c:controld_record_pending_op) -/
def beginOrder (o : Order) (s : Step) : Step :=
  if s.n.refuses o then
    tellDc ⟨o, .refused⟩ s
  else s.emit (.begin o)

/-- Begin an operation on a resource that the executor does not have any more, or refuse it for the state.
That it began is recorded first. Then the executor refuses it, which is sent to the DC, and the controller
has failed.

upstream: daemons/controld/controld_execd.c:do_lrm_rsc_op @ Pacemaker-2.1.11 (and `fake_op_status`,
`process_lrm_event`) -/
def beginUnregistered (o : Order) (s : Step) : Step :=
  if s.n.refuses o then beginOrder o s
  else (tellDc ⟨o, .refused⟩ (s.emit (.notBegun o))).map (·.raiseError .fail)

/-- Take an order: it waits for the metadata of the agent first if it is a start, or a check and the
metadata is not known yet.

upstream: daemons/controld/controld_execd.c:do_lrm_invoke @ Pacemaker-2.1.11 (and
lib/common/actions.c:crm_op_needs_metadata) -/
def takeOrder (o : Order) (s : Step) : Step :=
  match s.n.te with
  | none => s
  | some e =>
    if o.task = .start || (o.task = .other && !e.cached) then
      s.map (·.onEngine fun e => { e with asking := e.asking ++ [o] })
    else beginOrder o s

/-- An order comes to the controller: it has the executor register the resource, if that does not have it, and
takes the order.

upstream: daemons/controld/controld_execd.c:do_lrm_invoke @ Pacemaker-2.1.11 (and `get_lrm_resource`) -/
def invoked (o : Order) (s : Step) : Step :=
  if s.n.te.isNone then s else takeOrder o (s.emit .registers)

/-- Keep what the last operation that ended was, and record it in the CIB.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (and
`update_history_cache`) -/
def reportEnd (d : Done) (s : Step) : Step :=
  (s.map fun n => (n.onEngine ({ · with held := some d })).wake).emit (.wrote d)

/-! ## The graph, on the DC -/

/-- Order the action number `i`: by a message, or to the controller itself at once; or ask for the fencing of its
node.

upstream: daemons/controld/controld_te_actions.c:execute_rsc_action @ Pacemaker-2.1.11 (and
daemons/controld/controld_fencing.c:controld_execute_fence_action) -/
def orderAction (i : Nat) (s : Step) : Step :=
  match s.n.te.bind (·.actions[i]?) with
  | none => s
  | some a =>
    let s := s.map (·.onEngine (·.setAction i ({ · with ordered := true })))
    if a.fence then
      let downs (n : Node) := n.ids.filter fun p => p = a.order.node || n.expectedDown.contains p
      (s.map fun n => { n with expectedDown := downs n }).emit (.fences a.order)
    else
    let s := s.emit (.ordered a.order)
    if a.order.node = s.n.self then invoked a.order s
    else s.emit (.send (some a.order.node) (.order a.order))

/-- Whether a controller goes on with its transition: it has one that runs, in a state in which it looks
at it.

upstream: daemons/controld/controld_te_utils.c:te_graph_trigger @ Pacemaker-2.1.11 -/
def Node.goesOn (n : Node) : Bool := !n.exited && n.graph = .running && !n.state.leavesGraph

/-- Go through the graph of the transition, if one runs: order what can be ordered, and end the
transition if it is over. The scheduler runs again if an abort asked for it.

upstream: daemons/controld/controld_te_utils.c:te_graph_trigger @ Pacemaker-2.1.11 (and
daemons/controld/controld_te_actions.c:notify_crmd) -/
def drive (r : Reading) : Nat → Step → Step
  | 0, s => s.emit .outOfFuel
  | fuel + 1, s => match s.n.te with
    | none => s
    | some e =>
      if !s.n.goesOn then s
      else match e.ready with
        | some i => drive r fuel (orderAction i s)
        | none => if e.over then s.andThen (graphEnds r e.restart) else s

/-- The orders that a DC may give in one step: more than any graph of `plans` has actions.

upstream: none (the bound of the model's loop) -/
def driveFuel : Nat := 100

/-! ## The events -/

/-- The scheduler answered the DC with a transition, number `graph`. If one runs still, that is aborted.
Else it begins, also if the answer is not the one that the DC waits for any more (`current`): then the
scheduler is to run again too.

upstream: daemons/controld/controld_transition.c:do_te_invoke @ Pacemaker-2.1.11 (`A_TE_INVOKE`, by
`I_PE_SUCCESS`, without `transition-delay`) -/
def begins (current : Bool) (graph : Nat) (ps : List Planned) (n : Node) : Node :=
  if n.exited || !n.dc || n.state ≠ .policyEngine then n
  else if n.graph = .running then n.abort
  else
    let n := if current then n else n.abort
    graphStarts (n.noDowns.onEngine fun e =>
      { e with graph, actions := e.unpack graph ps, aborted := 0, restart := false, unsure := [],
               standby := [], unfenced := [] })

/-- An order or a result is delivered. A result is for the DC, another node drops it.

upstream: daemons/controld/controld_messages.c:relay_message @ Pacemaker-2.1.11 (and
`send_msg_via_ipc`) -/
def handed (r : Reading) (src : NodeId) (m : Msg) (n : Node) : Step :=
  step r n fun s =>
    let s := s.map fun n => receive src m (n.processChanged src true)
    match m with
    | .order o => invoked o s
    | .result d => if s.n.dc then matchResult d s else s
    | _ => s

/-- The agent told its metadata for the order number `i` of those that wait for it: the operation
begins, or is refused. Whether the executor still has the resource (`registered`) is not looked at before.

upstream: daemons/controld/controld_execd.c:metadata_complete @ Pacemaker-2.1.11 -/
def metadataComes (r : Reading) (i : Nat) (n : Node) (registered : Bool := true) : Step :=
  match n.te.bind (·.asking[i]?) with
  | none => { n }
  | some o => step r (n.onEngine fun e => { e with asking := e.asking.eraseIdx i, cached := true })
      (if registered then beginOrder o else beginUnregistered o)

/-- An operation ended on the node: the controller keeps that, and records it in the CIB. The state
machine runs.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (and
`update_history_cache`) -/
def operationEnds (r : Reading) (d : Done) (n : Node) : Step := step r n (reportEnd d)

/-- The DC sees in the CIB that an operation ended.

upstream: daemons/controld/controld_te_callbacks.c:te_update_diff @ Pacemaker-2.1.11 -/
def sees (r : Reading) (d : Done) (n : Node) : Step :=
  step r n fun s => if s.n.watches then matchResult d s else s

/-- A result that is not recorded comes to a controller.

upstream: daemons/controld/controld_te_callbacks.c:process_te_message @ Pacemaker-2.1.11 -/
def takes (r : Reading) (d : Done) (n : Node) : Step :=
  step r n fun s => if s.n.dc then matchResult d s else s

/-- The DC aborts its transition for a change of the CIB, if it looks at that.

upstream: daemons/controld/controld_te_callbacks.c:te_update_diff @ Pacemaker-2.1.11 (and
`abort_unless_down`) -/
def lookAnew (s : Step) : Step := if s.n.watches then s.map (·.abort) else s

/-- The DC sees that the record of a node was deleted from the CIB, or the mark that the node's controller set
in the configuration as it told a client.

upstream: daemons/controld/controld_te_callbacks.c:process_delete_diff @ Pacemaker-2.1.11 (and
`te_update_diff_element_v2`, for the configuration) -/
def seesErased (r : Reading) (n : Node) : Step := step r n lookAnew

/-- The DC sees that a client changed the configuration.

upstream: daemons/controld/controld_te_callbacks.c:te_update_diff @ Pacemaker-2.1.11 (and
`te_update_diff_element_v2`) -/
def seesChange (r : Reading) (n : Node) : Step := step r n lookAnew

/-! ## The fencing of nodes -/

/-- What a DC does as the operations on the node `p` were deleted from the CIB: it aborts its transition, unless
that is having the node fenced.

upstream: daemons/controld/controld_te_callbacks.c:abort_unless_down @ Pacemaker-2.1.11 -/
def lookUnlessDown (p : NodeId) (s : Step) : Step :=
  if s.n.expectedDown.contains p then s else lookAnew s

/-- The DC sees that the operations on the node `p`, which was fenced, were deleted from the CIB.

upstream: daemons/controld/controld_te_callbacks.c:process_delete_diff @ Pacemaker-2.1.11 -/
def seesFenced (r : Reading) (p : NodeId) (n : Node) : Step := step r n (lookUnlessDown p)

/-- Count that the node `p` could not be fenced, or, if it was, begin anew.

upstream: daemons/controld/controld_fencing.c:st_fail_count_increment @ Pacemaker-2.1.11 (and
`st_fail_count_reset`) -/
def Node.countFencing (n : Node) (p : NodeId) (ok : Bool) : Node :=
  n.onFencing fun f => { f with failures := f.failures.modify p fun k => if ok then 0 else k + 1 }

/-- Whether the node `p` could not be fenced too often for another transition to follow at once.

upstream: daemons/controld/controld_fencing.c:too_many_st_failures @ Pacemaker-2.1.11 -/
def Node.tooManyFailures (n : Node) (p : NodeId) : Bool :=
  (n.te.bind (·.fencing)).any fun f => f.max ≤ f.failures.getD p 0

/-- What a controller does with the fencer's answer to its request `o`. The action of its transition is done, or
failed; any other answer is dropped. That there is no device for the node is left out.

upstream: daemons/controld/controld_fencing.c:tengine_stonith_callback @ Pacemaker-2.1.11 (and
`abort_for_stonith_failure`) -/
def takeAnswer (o : Order) (ok : Bool) (s : Step) : Step :=
  let action := if s.n.dc && s.n.graph = .running then s.n.te.bind (·.named o.name) else none
  let setAction (s : Step) (f : GraphAction → GraphAction) := s.map (·.onEngine (·.setAction o.name.action f))
  let p := o.node
  match action with
  | none => s
  | some a =>
    if ok then
      let s := if a.confirmed then s else recordFenced p (setAction s ({ · with confirmed := true }))
      s.map (·.countFencing p true)
    else
      (setAction s ({ · with confirmed := true, failed := true })).map fun n =>
        let n := n.countFencing p false
        n.abort topPriority (!n.tooManyFailures p)

/-- The step of a controller that gets the fencer's answer to its request.

upstream: daemons/controld/controld_fencing.c:tengine_stonith_callback @ Pacemaker-2.1.11 -/
def fenceAnswered (r : Reading) (o : Order) (ok : Bool) (n : Node) : Step := step r n (takeAnswer o ok)

/-- What a controller does with the news that the node `p` was fenced, or could not be: one whose own node that is
exits, for good. `own`: the controller had asked for it; `executed`: the fencer of its node did it.

upstream: daemons/controld/controld_fencing.c:handle_fence_notification @ Pacemaker-2.1.11 -/
def takeNews (p : NodeId) (ok own executed : Bool) (s : Step) : Step :=
  if ok && p = s.n.self then s.map ({ · with exited := true, staysDown := true, queue := [], acts := [] })
  else
    let s := if s.n.dc then s else s.map (·.countFencing p ok)
    if !ok then s else
      let s := if s.n.dc then
          let s := recordFenced p s
          if own then s else s.map (·.abort)
        else if s.n.dcName.all (· = p) then
          (if executed then recordFenced p s else s).map (·.onFencing fun f => { f with cleanup := f.cleanup ++ [p] })
        else s
      s.map (·.peerDown p)

/-- The step of a controller that gets the news of a fencing.

upstream: daemons/controld/controld_fencing.c:handle_fence_notification @ Pacemaker-2.1.11 -/
def fenceTold (r : Reading) (p : NodeId) (ok own executed : Bool) (n : Node) : Step :=
  step r n (takeNews p ok own executed)

/-! ## The removal of a node -/

/-- A client asks the controller to have the node `p` forgotten: it tells all controllers of its part, itself
too.

upstream: daemons/controld/controld_messages.c:relay_message @ Pacemaker-2.1.11 -/
def relayForget (p : NodeId) (n : Node) : Step := ({ n } : Step).emit (.send none (.forget p))

/-! ## The erasure of the history -/

/-- How an operation ends that the executor drops with the resource before it has begun it: with the exit
status 0, which means of a check that the resource runs.

upstream: daemons/execd/execd_commands.c:free_rsc @ Pacemaker-2.1.11 (and `create_lrmd_cmd`) -/
def cancelled (o : Order) : Done := ⟨o, if o.task = .stop then .stopped else .running⟩

/-- The controller drops what it knew of the resource, and has the record in the CIB deleted. If a client
asked for it now (`told`), or clients wait, they are told.

upstream: daemons/controld/controld_execd.c:delete_rsc_entry @ Pacemaker-2.1.11 -/
def forget (told : Bool) (s : Step) : Step :=
  let told := told || (s.n.te.any (·.waits))
  (s.map (·.onEngine ({ · with held := none, waits := false }))).emit (.erased told)

/-- A client asks to have the history of the resource erased. If the executor has it (`known`), that drops it.
If an operation is under way (`busy`), the client waits.

upstream: daemons/controld/controld_execd.c:do_lrm_delete @ Pacemaker-2.1.11 (and `delete_resource`,
`process_lrm_event`) -/
def eraseAsked (known busy : Bool) (s : Step) : Step :=
  let s := if known then s.emit .unregisters else s
  if known && busy then s.map (·.onEngine ({ · with waits := true })) else forget true s

/-- An operation ends whose resource was dropped before that. If the resource is registered again, the end is
taken like any other. Else the result is sent to the DC and recorded nowhere, and the history is erased.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 -/
def looseEnd (registered : Bool) (d : Done) (early : Bool) (s : Step) : Step :=
  if registered then reportEnd d s else forget false (tellDc d s early)

/-- The step in which a client asks to have the history erased. If it waits then, the operations `dropped` end,
which had not begun: the first of them has the history erased all the same. That they are told to the
controller one by one, a moment later, is left out.

upstream: daemons/controld/controld_execd.c:do_lrm_delete @ Pacemaker-2.1.11 (and `process_lrm_event`) -/
def erase (r : Reading) (known busy : Bool) (dropped : List Order) (early : Bool) (n : Node) : Step :=
  step r n fun s =>
    let s := eraseAsked known busy s
    if known && busy then dropped.foldl (fun s o => looseEnd false (cancelled o) early s) s else s

/-- The step in which an operation ends whose resource was dropped.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 -/
def looseEnds (r : Reading) (registered : Bool) (d : Done) (early : Bool) (n : Node) : Step :=
  step r n (looseEnd registered d early)

/-- The time for the result of the action number `i` is up, if it is still waited for.

upstream: daemons/controld/controld_te_callbacks.c:action_timer_callback @ Pacemaker-2.1.11 -/
def timeUp (r : Reading) (i : Nat) (n : Node) : Step :=
  if !n.runs (.action i) then { n } else step r n (giveUp i)

/-- Something that is not modelled aborts the transition of the DC, such as a change of the
configuration.

upstream: daemons/controld/controld_te_utils.c:abort_transition_graph @ Pacemaker-2.1.11 -/
def interrupted (r : Reading) (n : Node) : Step :=
  if !n.dc then { n } else step r n (·.map (·.abort))

end PcmkVerif.Model.Controld
