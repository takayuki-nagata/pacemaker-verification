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

/-- Whether the controller writes to the CIBs of all nodes, and not only to its own.

upstream: daemons/controld/controld_cib.c:crmd_cib_smart_opt @ Pacemaker-2.1.11 -/
def Node.writesToAll (n : Node) : Bool := !(n.state = .election || n.state = .pending)

/-- Begin an operation, or refuse it. A refusal is not recorded but goes to whoever is the DC, and to
the controller itself at once if it is. Who ordered the operation is not looked at.

upstream: daemons/controld/controld_execd.c:do_lrm_rsc_op @ Pacemaker-2.1.11 (and
`controld_ack_event_directly`; daemons/controld/controld_cib.c:controld_record_pending_op) -/
def beginOrder (o : Order) (s : Step) : Step :=
  if s.n.refuses o then
    if s.n.dc then matchResult ⟨o, .refused⟩ s else s.emit (.send none (.refusal o))
  else s.emit (.begin o s.n.writesToAll)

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

/-- Keep what the last operation that ended was, and record it in the CIB.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (and
`update_history_cache`) -/
def reportEnd (d : Done) (s : Step) : Step :=
  (s.map fun n => (n.onEngine ({ · with held := some d })).wake).emit (.wrote d s.n.writesToAll)

/-! ## The graph, on the DC -/

/-- Order the action number `i`: by a message, or to the controller itself at once.

upstream: daemons/controld/controld_te_actions.c:execute_rsc_action @ Pacemaker-2.1.11 -/
def orderAction (i : Nat) (s : Step) : Step :=
  match s.n.te.bind (·.actions[i]?) with
  | none => s
  | some a =>
    let s := (s.map (·.onEngine (·.setAction i ({ · with ordered := true })))).emit (.ordered a.order)
    if a.order.node = s.n.self then takeOrder a.order s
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
    graphStarts (n.onEngine fun e =>
      { e with graph, actions := e.unpack graph ps, aborted := 0, restart := false })

/-- An order or a refusal is delivered. A refusal is for the DC, another node drops it.

upstream: daemons/controld/controld_messages.c:relay_message @ Pacemaker-2.1.11 (and
`send_msg_via_ipc`) -/
def handed (r : Reading) (src : NodeId) (m : Msg) (n : Node) : Step :=
  step r n fun s =>
    let s := s.map fun n => receive src m (n.processChanged src true)
    match m with
    | .order o => takeOrder o s
    | .refusal o => if s.n.dc then matchResult ⟨o, .refused⟩ s else s
    | _ => s

/-- The agent told its metadata for the order number `i` of those that wait for it: the operation
begins, or is refused.

upstream: daemons/controld/controld_execd.c:metadata_complete @ Pacemaker-2.1.11 -/
def metadataComes (r : Reading) (i : Nat) (n : Node) : Step :=
  match n.te.bind (·.asking[i]?) with
  | none => { n }
  | some o => step r (n.onEngine fun e => { e with asking := e.asking.eraseIdx i, cached := true })
      (beginOrder o)

/-- An operation ended on the node: the controller keeps that, and records it in the CIB. The state
machine runs.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (and
`update_history_cache`) -/
def operationEnds (r : Reading) (d : Done) (n : Node) : Step := step r n (reportEnd d)

/-- The DC sees in the CIB that an operation ended.

upstream: daemons/controld/controld_te_callbacks.c:te_update_diff @ Pacemaker-2.1.11 -/
def sees (r : Reading) (d : Done) (n : Node) : Step :=
  step r n fun s => if s.n.watches then matchResult d s else s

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
