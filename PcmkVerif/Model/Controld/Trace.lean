-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Properties
import PcmkVerif.Model.Validate

/-!
# The controllers: trace validation

What a run of the test bed shows of the controllers, as the model can say it: for every node, the
sequence of the lines that its controller logged and that the model logs too (`Note`), with what the
environment gave the controller where the model has to be told (`Given`), and one more sequence of the
faults, each with the span of time in which it took effect. `testbed/reduce_controld.py` makes the trace.

The model takes loose runs (`Cluster.loose`), from every node down. A transition makes the
observations of `project`: the lines that its step logs, all of them and in their order. The monitor
(`validator`) consumes them from the sequence that they belong to. Of the last step before a crash, a kill or the end
of the trace, the log may have only the first lines (`Config.fitting`), if that came within two seconds
(`cutWindow`). Across sequences it keeps the order
of the times at which the steps began, as the monitors of the other models do (`Positions.inOrder`).
A transition without an observation is allowed only where the log has no line for it
(`Move.maySilent`): the ordering of a message, a controller that joins or leaves the process group, a
run of the state machine that logs nothing, and a change of the membership that corosync did not tell.
No budget limits the others, since each needs an observation: a fault, a timer, a synchronization
that fails, a client's change (`cib-edited`) and what wakes the state machine.

What makes a trace accepted though Pacemaker did something that the model does not say:
* what the environment gives is believed: a wrong processor time, version, order of the nodes or set of
  nodes being fenced shows only in what follows from it. A trace may also give a value that no step
  uses, and that it lacks a value shows only in what follows too: the model goes on with the one before
  (in an answer to an offer, with the version 0.0.0);
* the kinds of lines that `testbed/reduce_controld.py` does not make into observations constrain
  nothing, nor do inputs, messages and timers that the model leaves out;
* a message may be ordered any time after it was sent, and a controller that is killed may still send
  what it had queued;
* nothing that is still to happen is ever asked for, at the end of a trace or within it: the answers of
  the CIB manager, the changes of the membership, the timers. A timer that is set may run out at any
  time, whatever its length;
* the version of the CIB that a controller read for its answer to an offer is any of those that the
  trace names, all that the node's CIB had between the offer and the answer (`Note.givens`);
* the start of a node shows only that node, not the part of the cluster that it joins, and which of the
  latest messages are missed at a split or a crash is free;
* the lines that a step lacks at its end pass for cut off when the node's next crash or kill, or the end
  of the trace, comes within `cutWindow` and the controller logged nothing else before. The model does
  the whole step all the same, with the messages that it sends.

What makes a trace of a correct run rejected:
* what the approximations of the model leave out (`docs/METHODOLOGY.md`, "Approximations of the
  models"): an orderly shutdown, a controller that pacemakerd kills as it does not answer, and a failure
  of the CIB manager to answer a query or to record a node that joined, among others;
* something that comes between the answer of the scheduler, or the request to have it run again, and the
  run of the state machine that follows it (`atOnce`);
* a crash between the lines of which the reducer makes one observation (`group`);
* a node that was frozen in the middle of a step and crashed, or was still frozen as the trace ended, more
  than `cutWindow` after its last line;
* a fault whose span the reducer gives too short.

`PcmkVerif.Proofs.Controld.search_rejected`: when the search rejects a trace, no loose run of the model
is one that the monitor accepts.
-/

namespace PcmkVerif.Model.Controld

open Election (NodeId)
open Cib (Version sortNodes normParts)
open Validate

/-- An observation of the trace, logged at `t` milliseconds: a line of a controller's log, what the
environment gave a node, or a fault, all as a `Note`. A fault took effect between `t` and `t + span`.

upstream: none (the observations trace validation compares) -/
structure Timed where
  t : Nat
  span : Nat := 0
  obs : Note
  deriving BEq, Hashable, Repr

/-- When an observation happened at the latest.

upstream: none (the observations trace validation compares) -/
def Timed.latest (o : Timed) : Nat := o.t + o.span

/-- A trace: the number of nodes, and the sequences, one per node and then the driver's.

upstream: none (the observations trace validation compares) -/
structure Trace where
  nodes : Nat
  seqs : List (List Timed)
  deriving Repr

/-- What the environment gave a node, as an observation.

upstream: none (the observations trace validation compares) -/
def Given.note : Given → Note
  | .cpu us => { kind := "cpu", args := [.num us] }
  | .version v => { kind := "version", args := [.num v.adminEpoch.toNat, .num v.epoch.toNat,
      .num v.numUpdates.toNat] }
  | .table l => { kind := "table", args := [.nodes l] }
  | .downs l => { kind := "downs", args := [.nodes l] }
  | .fenced p => { kind := "fenced", args := [.num p] }

/-- The versions that a list of numbers names, three for each.

upstream: none (the observations trace validation compares) -/
def versionsOf : List Arg → List Version
  | .num a :: .num e :: .num u :: rest => ⟨a, e, u⟩ :: versionsOf rest
  | _ => []

/-- What an observation says that the environment gave a node, if it is one of those: one of these. Only
the version of the CIB may be one of several: no line says which of them the controller read, where the
CIB changed between the offer and the answer.

upstream: none (the observations trace validation compares) -/
def Note.givens (o : Note) : List Given :=
  match o.kind, o.args with
  | "cpu", [.num us] => [.cpu us]
  | "version", args => (versionsOf args).map .version
  | "table", [.nodes l] => [.table l]
  | "downs", [.nodes l] => [.downs l]
  | "fenced", [.num p] => [.fenced p]
  | _, _ => []

/-- The observations of a step, with their sequence: the node's, or the driver's (number `nodes`).

upstream: none (the observations trace validation compares) -/
def project (nodes : Nat) (e : Event) : Nat × List Note :=
  let driver (kind : String) (args : List Arg) := (nodes, [({ kind, args } : Note)])
  match e.action with
  | .crash n => driver "crash" [.num n]
  | .boot n _ => driver "boot" [.num n]
  | .kill n => driver "kill" [.num n]
  | .partition part g =>
    driver "partition" ((normParts [g, part.filter (!g.contains ·)]).map .nodes)
  | .merge a b => driver "merge" [.nodes (sortNodes (a ++ b))]
  | .reform p => driver "reform" [.nodes p]
  | .given n g => (n, [g.note])
  | .deliver n _ | .view n _ | .order n | .timer n .. | .query n | .sync n .. | .record n _
  | .start n | .graphStarts n | .graphEnds n _ | .recalculate n | .tick n | .leave n | .spawn n
  | .join n | .resume n | .wake n | .edited n | .skipView n | .operationEnds n _ | .metadata n _
  | .restartScheduler n | .plan n .. | .looseEnds n .. | .erase n _ | .remove n
  | .fenceAnswer n .. | .fenceTell n .. => (n, e.notes)
  | .standby .. | .purge .. | .fenceAsk .. | .fenceOff .. | .fenceReport .. | .fenceLate .. => (nodes, [])
  | .change _ => (nodes, [])

/-- Whether an event may leave no observation. The others only happen where the trace shows them.

upstream: none (the monitor of trace validation) -/
def Move.maySilent : Move → Bool
  | .order _ | .join _ | .leave _ | .resume _ | .skipView _ => true
  | _ => false

/-- How far the monitor has consumed each sequence.

upstream: none (the monitor of trace validation) -/
structure Config extends Positions where
  deriving BEq, Hashable, Repr

/-- A trace with what is left of each sequence from each position on.

upstream: none (the monitor of trace validation) -/
structure Indexed extends Trace where
  rests : Array (Array (List Timed))
  ends : Nat

/-- The trace with its index, and the time of its last observation.

upstream: none (the monitor of trace validation) -/
def Trace.index (tr : Trace) : Indexed := { tr with
  rests := allSuffixes tr.seqs
  ends := (tr.seqs.filterMap (·.getLast?)).foldl (fun t o => max t o.t) 0 }

/-- How long after the last line that a step shows, in milliseconds, a crash, a kill or the end of the
trace may have cut it off. Of the actions that the model has, one sleeps for a second
(`do_cl_join_query`); the others do not wait, and a second more is what the attribute manager's monitor allows a step
(`Attrd.cutWindow`).

upstream: none (the monitor of trace validation: an assumption on the time that a step takes) -/
def cutWindow : Nat := 2000

/-- How many of the next observations of sequence `j` are those of a step that logs `mine`: all, or
those that the process logged before it ended in the middle of the step. Then they are all that it
logged since the step began, up to its next `start` or the end of its sequence, and within `cutWindow`
after the last of them the node's next crash or kill began, or, if none is to come and the node does
not start again, the trace ended. 0 if they do not fit.

upstream: none (the monitor of trace validation) -/
def Config.fitting (tr : Indexed) (c : Config) (j : Nat) (mine : List Note) : Nat :=
  let window := (c.rest tr.rests j).take mine.length
  if window.map (·.obs) == mine then mine.length else
    let shown := window.takeWhile (·.obs != { kind := "start" })
    let last := (shown.getLast?.map (·.t)).getD 0
    let ended := match (c.rest tr.rests tr.nodes).find? fun o =>
        (o.obs.kind == "crash" || o.obs.kind == "kill") && o.obs.args == [.num j] with
      | some o => o.t ≤ last + cutWindow
      | none => shown.length = window.length && tr.ends ≤ last + cutWindow
    if ended && shown.map (·.obs) == mine.take shown.length then shown.length else 0

/-- Consume the observation that says what the environment gives node `n`, if that is the next one there,
`g` is one of the things that it may say (`Note.givens`), and it may come now.

upstream: none (the monitor of trace validation) -/
def Config.consumeGiven (tr : Indexed) (c : Config) (n : NodeId) (g : Given) : Option Config :=
  (c.head tr.rests n).bind fun o =>
    if o.obs.givens.contains g && c.inOrder tr.rests Timed.latest o.t then
      some { pos := c.pos.modify n (· + 1) }
    else none

/-- Consume the observations of a step, if they are the next ones of its sequence, and the first of
them may come now.

upstream: none (the monitor of trace validation) -/
def Config.consumeStep (tr : Indexed) (c : Config) (e : Event) : Option Config :=
  let (j, mine) := project tr.nodes e
  match (c.rest tr.rests j).take mine.length with
  | [] => if mine.isEmpty && e.action.maySilent then some c else none
  | first :: _ =>
    let n := c.fitting tr j mine
    if n ≠ 0 && c.inOrder tr.rests Timed.latest first.t then
      some { pos := c.pos.modify j (· + n) }
    else none

/-- Consume the observations of an event, if the monitor allows it.

upstream: none (the monitor of trace validation) -/
def Config.consume (tr : Indexed) (c : Config) (e : Event) : Option Config :=
  match e.action with
  | .given n g => c.consumeGiven tr n g
  | _ => c.consumeStep tr e

/-- Whether a kind of event may make a transition that the monitor allows, by the next observation of
the driver: a fault only as the next one there.

upstream: none (the monitor of trace validation) -/
def worth (driver : Option Timed) : Kind → Bool
  | .crash _ => driver.any (·.obs.kind == "crash")
  | .boot .. => driver.any (·.obs.kind == "boot")
  | .kill _ => driver.any (·.obs.kind == "kill")
  | .partition .. => driver.any (·.obs.kind == "partition")
  | .merge .. => driver.any (·.obs.kind == "merge")
  | .reform _ => driver.any (·.obs.kind == "reform")
  | _ => true

/-- What the next observation of each node says that the environment gives it.

upstream: none (the monitor of trace validation) -/
def Config.givenNext (tr : Indexed) (c : Config) : List Kind :=
  (List.range tr.nodes).flatMap fun n =>
    ((c.head tr.rests n).map (·.obs.givens)).getD [] |>.map (.given n)

/-- Everything that the trace says that the environment gives a node.

upstream: none (the monitor of trace validation) -/
def Trace.givens (tr : Trace) : List Kind :=
  (List.range tr.nodes).flatMap fun n =>
    (tr.seqs.getD n []).flatMap fun o => o.obs.givens.map (.given n)

/-- The deliveries of the process group that node `j` shows next, until its controller is started
again: at most `horizon` observations are read.

upstream: none (the monitor of trace validation) -/
def Config.coming (tr : Indexed) (c : Config) (j : Nat) (horizon : Nat := 400) : List Note :=
  let started : Note := { kind := "start" }
  let os := ((c.rest tr.rests j).take horizon).map (·.obs)
  (os.takeWhile (· != started)).filter fun o => o.kind == "got" || o.kind == "group"

/-- Whether what a step puts into the inboxes is what the trace shows that these nodes get next: 2 if it
is, 0 if it is not, and 1 if the step puts nothing there. The search tries the steps in this order
(`Validator.turn`): a message that is ordered at the wrong place shows only much later.

upstream: none (the monitor of trace validation) -/
def Config.fits (tr : Indexed) (c : Config) (s t : Cluster) : Nat :=
  let heard (d : Delivery) : List Note := (Move.deliver 0 d).taken
  let grown := (List.range tr.nodes).filterMap fun j =>
    let old := (s.member j).inbox
    let new := (t.member j).inbox
    if new.length ≤ old.length then none else
      some (((c.coming tr j).drop (old.flatMap heard).length).zip
        ((new.drop old.length).flatMap heard))
  if grown.isEmpty then 1 else if grown.all (·.all fun (a, b) => a == b) then 2 else 0

/-- The validator of a trace: a cluster in a loose run, monitored.

upstream: none (the monitor of trace validation) -/
def validatorWith (tr : Indexed) : Validator Cluster Kind Event Config where
  kinds s := looseKinds s ++ tr.givens
  enabled s k := (looseKinds s ++ tr.givens).contains k
  gen := gen
  guide c s := (looseKinds s).filter (worth (c.head tr.rests tr.nodes)) ++ c.givenNext tr
  step c _ e _ := c.consume tr e
  skip _ _ := []
  done c _ := c.finished tr.rests
  progress c := c.consumed
  turn c s _ t := c.fits tr s t

/-- The validator of a trace.

upstream: none (the monitor of trace validation) -/
def validator (tr : Trace) : Validator Cluster Kind Event Config := validatorWith tr.index

/-- Where a run of the test bed starts: every node down.

upstream: none (the test bed starts every node) -/
def initialDown (nodes : Nat) : Cluster :=
  let ids := List.range nodes
  let member (n : NodeId) : Member :=
    let m := Member.idle n nodes
    { m with ctl := { m.ctl with deferred := true } }
  { members := ids.map member, parts := [], rings := ids.map fun _ => 1, loose := true,
    budget := {} }

/-- Where a validation starts.

upstream: none (the monitor of trace validation) -/
def Trace.start (tr : Trace) : Cluster × Config :=
  (initialDown tr.nodes, { pos := tr.seqs.map fun _ => 0 })

end PcmkVerif.Model.Controld
