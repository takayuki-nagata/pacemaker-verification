-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Score
import PcmkVerif.Model.Rule.Conditions

/-!
# Rules: blocks of names and values

Which of several blocks with rules and scores give the values of options (`pe_eval_nvpairs`). What an `id-ref` refers to
is in place here, and the children are only those that the caller asks for (`selectBlocks`).
-/

namespace PcmkVerif.Model.Rule

open PcmkVerif.Model PcmkVerif.Model.Date

/-- An element with `nvpair` elements, each with its name and value, and with rules. `element` is the name of the child
itself, also if the rest comes from what its `id-ref` refers to.

upstream: lib/pengine/rules.c:unpack_attr_set @ Pacemaker-2.1.11 (what it reads, with `sort_pairs` and `populate_hash`) -/
structure Block where
  element : List Char
  id : Attr := none
  score : Attr := none
  rules : List Condition := []
  pairs : List (Attr × Attr) := []

/-- The score of a block, 0 if it has none or one that cannot be read. The scores of `red` and the like are 0 here,
as they are until the scheduler has read the options of the cluster.

upstream: lib/common/xml.c:pcmk__xe_get_score @ Pacemaker-2.1.11 (called by `sort_pairs`) -/
def Block.rank (b : Block) : Int := char2score {} (b.score.map String.ofList)

/-- Whether the block `a`, which is before `b` in the list to sort, stays there.

upstream: lib/pengine/rules.c:sort_pairs @ Pacemaker-2.1.11 (its result is not positive) -/
def staysBefore (first : Attr) (overwrite : Bool) (a b : Block) : Bool :=
  if a.id = first then true
  else if b.id = first then false
  else if overwrite then a.rank ≤ b.rank else b.rank ≤ a.rank

/-- The children of an element that are blocks of the kind that the caller asks for, or all.

upstream: lib/pengine/rules.c:make_pairs @ Pacemaker-2.1.11 -/
def selectBlocks (wanted : Attr) (children : List Block) : List Block :=
  children.filter fun b => wanted = none || wanted = some b.element

/-- The blocks in the order in which they are evaluated: the list is made back to front, and the sort is stable.

upstream: lib/pengine/rules.c:make_pairs @ Pacemaker-2.1.11 (and `pe_eval_nvpairs`, which sorts) -/
def orderBlocks (first : Attr) (overwrite : Bool) (blocks : List Block) : List Block :=
  blocks.reverse.mergeSort (staysBefore first overwrite)

/-- Names with their values, each name once.

upstream: none (GLib's `GHashTable`) -/
abbrev Table := List (List Char × List Char)

/-- Put the value of an `nvpair` into the table.

upstream: lib/pengine/rules.c:populate_hash @ Pacemaker-2.1.11 (its loop) -/
def storePair (overwrite : Bool) (table : Table) : Attr × Attr → Table
  | (some name, some value) =>
    let others := table.filter (·.1 ≠ name)
    if strEqCasei value "#default".toList then others
    else if (table.lookup name).isNone || overwrite then (name, value) :: others
    else table
  | _ => table

/-- Evaluate the rules of a block, and take its values if they pass.

upstream: lib/pengine/rules.c:unpack_attr_set @ Pacemaker-2.1.11 (and `populate_hash`) -/
def evaluateBlock (clock : Int) (input : RuleInput) (overwrite : Bool) (held : Table × Option Time) (b : Block) :
    Option (Table × Option Time) :=
  (evaluateRules clock input b.rules held.2).map fun (passes, next) =>
    (if passes then b.pairs.foldl (storePair overwrite) held.1 else held.1, next)

/-- Evaluate blocks one after the other.

upstream: lib/pengine/rules.c:pe_eval_nvpairs @ Pacemaker-2.1.11 (its `g_list_foreach`) -/
def evaluateInOrder (clock : Int) (input : RuleInput) (overwrite : Bool) :
    List Block → Table × Option Time → Option (Table × Option Time)
  | [], held => some held
  | b :: rest, held => (evaluateBlock clock input overwrite held b).bind (evaluateInOrder clock input overwrite rest)

/-- Take the values that the blocks in an element give, into a table that may have some already; `first` is the ID of the
block that the caller wants evaluated first. `none` if the evaluation of a rule never ends. A caller that does not ask for the
time of the next change gets the same values.

upstream: lib/pengine/rules.c:pe_eval_nvpairs @ Pacemaker-2.1.11 -/
def evaluateBlocks (clock : Int) (input : RuleInput) (wanted first : Attr) (overwrite : Bool) (children : List Block)
    (held : Table × Option Time) : Option (Table × Option Time) :=
  evaluateInOrder clock input overwrite (orderBlocks first overwrite (selectBlocks wanted children)) held

end PcmkVerif.Model.Rule

