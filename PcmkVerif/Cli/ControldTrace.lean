-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Controld.Trace
import PcmkVerif.Cli.ControldExplore
import PcmkVerif.Cli.Validate

/-!
# Traces of the controllers on the command line

The trace that `pcmk-model validate --model controld` reads (`PcmkVerif.Model.Controld.Trace`):

    {"nodes": 3, "sequences": [[OBS, ...], ..., [FAULT, ...]]}

one sequence per node and then the driver's (the nodes are numbered from 0 in that order), and each
observation an object with `"t"` (milliseconds), `"span"` (optional, for a fault), `"kind"` and
`"args"`, a list of numbers, words and lists of nodes.
-/

namespace PcmkVerif.Cli.ControldTrace

open Lean (Json ToJson toJson)
open PcmkVerif.Model.Controld PcmkVerif.Model.Validate
open PcmkVerif.Cli.ControldExplore (shown)

/-- The kinds of lines that the steps of the model log, each with the form of its arguments: `n` a number,
`i` a node, `w` a word, `l` a list of nodes, `m` the operation of a message, `a` a node or `all`. A trace
with another line is an error of the reducer, and would be rejected for no reason in the run. -/
def lineForms : List (String × String) :=
  [("accepted-count", "nn"), ("all-answered", "n"), ("announces", ""), ("check-complete", "n"),
    ("check-finalized", "nn"), ("check-integrated", "nn"), ("check-membership", "n"),
    ("check-no-cib", "n"), ("check-over", "nn"), ("check-welcomed", "nn"), ("cib-edited", ""),
    ("confirm-early", "ni"), ("confirm-ignored", "i"), ("confirm-other-round", "ni"),
    ("confirm-recorded", "n"), ("confirm-taken", "ni"), ("controller-node", "iw"),
    ("controller-peer", "iw"), ("controller-started", ""), ("count-all", ""), ("count-fewer", "nn"),
    ("count-membership", ""), ("count-more", "nn"), ("count-unconfirmed", "n"), ("cpu-less", "nn"),
    ("cpu-more", "nn"), ("dc-conflict", "i"), ("dc-died", "i"), ("dc-left", "i"), ("dc-queried", ""),
    ("dc-recorded", ""), ("dc-release", ""), ("dc-released", ""), ("dc-set", "i"), ("dc-takeover", ""),
    ("dc-unset", "i"), ("election-timed-out", ""), ("finalize-delayed", "n"), ("finalize-nobody", "n"),
    ("finalize-unanswered", "nn"), ("fsa-input", "ww"), ("fsa-transition", "ww"), ("got", "im"),
    ("group", "ll"), ("join-accepted", "niw"), ("join-answered", "ni"), ("join-finalized", "nni"),
    ("join-generation", "nnn"),
    ("join-round", "n"), ("membership-changed", ""), ("not-electing", ""), ("not-voting", "w"),
    ("offer-discarded", "i"), ("offer-forgotten", "n"), ("offer-inactive", "ni"), ("offer-known", "ni"),
    ("offer-made", "ni"), ("offer-membership", "n"), ("offers-all", "nn"), ("offers-appeared", "n"),
    ("offers-one", "nn"), ("other-dc", "iw"), ("quorum-written", "w"), ("recovers", ""),
    ("request-ignored", "ni"), ("request-inactive", "ni"), ("request-rejected", "ni"), ("sent", "am"),
    ("some-silent", "n"), ("sync-failed", "niw"), ("sync-late", "nw"), ("sync-no-dc", "n"),
    ("sync-notifies", "nn"), ("te-active", ""), ("te-cancels", "w"), ("te-complete", ""),
    ("te-inactive", ""), ("te-runs", ""), ("timer-popped", "w"), ("verdict-confirmed", "ni"),
    ("verdict-discarded", "i"), ("verdict-own", ""), ("verdict-rejects", "ni"), ("verdict-sent", "niw"),
    ("vote-damped", "ni"), ("vote-done", "niww"), ("vote-ignored", "niw"), ("vote-lost", "niwi"),
    ("vote-pass", "niwi"), ("vote-started", "n"), ("vote-won", ""), ("votes-missing", "nn")]

/-- The forms of what the environment gives a node, and of the start of its controller. That of `version`
may come several times over (`Note.givens`). -/
def givenForms : List (String × String) :=
  [("cpu", "n"), ("downs", "l"), ("fenced", "i"), ("start", ""), ("table", "l"), ("version", "nnn")]

/-- The forms of the faults. -/
def faultForms : List (String × String) :=
  [("boot", "i"), ("crash", "i"), ("kill", "i"), ("merge", "l"), ("partition", "ll"), ("reform", "l")]

/-- The operations of the messages of the model (`Msg.op`). -/
def operations : List String :=
  ["vote", "no-vote", "join_announce", "join_offer", "join_request", "join_ack_nack", "join_confirm",
    "noop", "lrm_invoke", "rm_node_cache"]
example (m : Msg) : m.op ∈ operations := by
  unfold Msg.op operations
  split <;> simp

/-- Whether an argument has a form, in a trace of `nodes` nodes. -/
def hasForm (nodes : Nat) : Char → Arg → Bool
  | 'n', .num _ => true
  | 'i', .num n | 'a', .num n => n < nodes
  | 'a', .word w => w == "all"
  | 'w', .word _ => true
  | 'm', .word w => operations.contains w
  | 'l', .nodes l => l.all (· < nodes) && l.eraseDups.length == l.length
  | _, _ => false

/-- Read an argument of an observation. -/
def parseArg : Json → Except String Arg
  | .str w => pure (.word w)
  | j@(.arr _) => .nodes <$> Lean.fromJson? j
  | j => .num <$> j.getNat?

/-- Read an observation. -/
def parseObs (j : Json) : Except String Timed := do
  let args : List Json ← Validate.fieldD j "args" []
  pure { t := ← Validate.field j "t", span := ← Validate.fieldD j "span" 0,
         obs := { kind := ← Validate.field j "kind", args := ← args.mapM parseArg } }

/-- Check an observation of a node's sequence, or of the driver's: its kind belongs there, and its
arguments have the form of the kind. Only a fault has a span. -/
def checkObs (nodes : Nat) (driver : Bool) (o : Timed) : Except String Unit := do
  let forms := if driver then faultForms else lineForms ++ givenForms
  match forms.lookup o.obs.kind with
  | none => throw s!"unknown kind {o.obs.kind} on the sequence of {if driver then "the driver" else "a node"}"
  | some once =>
    let times := if o.obs.kind == "version" then max 1 (o.obs.args.length / once.length) else 1
    let form := String.join (List.replicate times once)
    unless form.length == o.obs.args.length && (form.toList.zip o.obs.args).all fun (f, a) =>
        hasForm nodes f a do
      throw s!"{o.obs.kind}: its arguments do not have the form {form}"
  unless driver || o.span == 0 do throw s!"{o.obs.kind}: only a fault has a span"

def argJson : Arg → Json
  | .num n => toJson n
  | .word w => toJson w
  | .nodes l => toJson l

def noteJson (o : Note) : Json :=
  Json.mkObj [("kind", toJson o.kind), ("args", toJson (o.args.map argJson))]

/-- Read a trace. -/
def parseTrace (j : Json) : Except String Trace := do
  let nodes ← Validate.field j "nodes"
  let seqs ← Validate.sequences j nodes parseObs (·.t)
    (fun o => o.obs.args.flatMap fun | .nodes l => l | _ => []) fun _ => pure ()
  for (s, i) in seqs.zipIdx do
    for o in s do checkObs nodes (i == nodes) o
  pure { nodes, seqs }

/-- A kind of event as JSON: its name, and all of it as Lean writes it. -/
def kindJson (k : Kind) : Json :=
  let words := (shown k).splitOn " "
  Json.mkObj [("event", toJson ((words.headD "?").replace "Kind." "")),
    ("args", toJson (" ".intercalate words.tail))]

/-- One kind of event for each constructor. -/
def everyKind : List Kind :=
  [.deliver 0, .view 0, .order 0, .timer 0 .dc false, .query 0, .sync 0 0 none, .record 0 true, .start 0,
    .graphStarts 0, .graphEnds 0 false, .recalculate 0, .tick 0, .change [], .leave 0, .spawn 0, .kill 0,
    .crash 0, .boot 0 [], .partition [] [], .merge [] [], .join 0, .resume 0, .wake 0, .edited 0,
    .given 0 (.cpu 0), .reform [], .skipView 0, .operationEnds 0,
    .metadata 0 0, .restartScheduler 0, .looseEnds 0, .erase 0, .standby [] 0, .remove 0, .purge false,
    .fenceAsk 0 1, .fenceOff 0 false, .fenceReport 0 true, .fenceLate 0, .fenceAnswer 0, .fenceTell 0 0]
example (k : Kind) : everyKind.any (·.ctorIdx == k.ctorIdx) := by cases k <;> rfl

/-- The properties to judge on the run that explains a trace: not `settles`, which follows runs of the
model on from a state, and those of a loose run do not end by themselves. -/
def judged : List (Model.Explore.Property Cluster Event) := properties.filter fun p =>
  p.name != "settles" && p.name != "expect-transition-ends"

/-- What `Validate.report` writes. -/
def output : Validate.Output Cluster Kind Event Config Timed where
  pos := (·.pos)
  obs o := (noteJson o.obs).mergeObj (Json.mkObj [("t", toJson o.t)])
  kind := kindJson
  everyKind := everyKind
  enabled s _ := toJson ((looseKinds s).map kindJson)
  properties := judged

/-- The model of the controllers for `pcmk-model validate`. -/
def model : Validate.Model where
  run j maxConfigs checkGuide := do
    let tr ← parseTrace j
    let v := validator tr
    let (s0, c0) := tr.start
    pure (Validate.report output v tr.seqs s0 c0 checkGuide (search v s0 c0 maxConfigs))

end PcmkVerif.Cli.ControldTrace
