-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Placement.Types
import PcmkVerif.Model.Rule.Blocks
import PcmkVerif.Model.Rule.Interval

/-!
# Placement: the meta-attributes of a resource, and its failures

A single primitive resource without a parent, and no template.
-/

namespace PcmkVerif.Model.Placement

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule

/-- A text is one of those that mean true.

upstream: lib/common/strings.c:crm_str_to_boolean @ Pacemaker-2.1.11 (called by `crm_is_true`) -/
def isTrue (a : Attr) : Bool := ["true", "on", "yes", "y", "1"].any (isNamed a)

/-! ## Meta-attributes -/

/-- Take an XML attribute of the resource as a meta-attribute, also an empty one.

upstream: lib/pengine/complex.c:dup_attr @ Pacemaker-2.1.11 (and the loop of `get_meta_attributes` that calls it) -/
def takeXmlAttribute (table : Table) (pair : List Char × List Char) : Table :=
  if strEqCasei pair.2 "#default".toList || (table.lookup pair.1).isSome then table
  else pair :: table

/-- Take the values of blocks that are children of an element, and ask for a re-check.

upstream: lib/pengine/utils.c:pe__unpack_dataset_nvpairs @ Pacemaker-2.1.11 (for `meta_attributes`, with no block first and no
value overwritten) -/
def takeMetaBlocks (clock : Int) (input : RuleInput) (children : List Block) (held : Table × Int) :
    Option (Table × Int) :=
  (evaluateBlocks clock input (some "meta_attributes".toList) none false children (held.1, none)).map
    fun (table, next) => (table, recheckAfter input.now next held.2)

/-- The meta-attributes of a resource, and the time of the re-check that was asked for, 0 if there is none. `xml` are the XML
attributes of its element, `own` the blocks in it, and `defaults` those in `rsc_defaults`.

upstream: lib/pengine/complex.c:get_meta_attributes @ Pacemaker-2.1.11 (for a resource without a parent, and no node) -/
def metaAttributes (clock : Int) (now : Time) (xml : Table) (own defaults : List Block) : Option (Table × Int) :=
  let input : RuleInput := { now, standard := xml.lookup "class".toList, provider := xml.lookup "provider".toList,
                             agent := xml.lookup "type".toList }
  (takeMetaBlocks clock input own (xml.foldl takeXmlAttribute [], 0)).bind (takeMetaBlocks clock input defaults)

/-- What the scheduler reads from the meta-attributes of a resource.

upstream: include/crm/common/resources.h:pe_resource_s @ Pacemaker-2.1.11 (`flags`, `stickiness`, `migration_threshold`,
`failure_timeout`, `next_role`) -/
structure Settings where
  isManaged : Bool
  maintenance : Bool
  stopped : Bool
  stickiness : Int
  threshold : Int
  timeout : Int
  allowUnhealthy : Bool

/-- The threshold that is used: a negative one is 1.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (its `migration_threshold`) -/
def usedThreshold (threshold : Int) : Int := if threshold < 0 then 1 else threshold

/-- `migration-threshold` as it is used.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (its `migration_threshold`) -/
def readThreshold (health : HealthScores) (a : Attr) : Int :=
  if a = none || isNamed a "default" then scoreInfinity else usedThreshold (char2score health (a.map String.ofList))

/-- `failure-timeout` in seconds; 0 if it is missing or refused.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (its `failure_timeout`) -/
def readFailureTimeout (a : Attr) : Int := (readInterval a).getD 0 / 1000

/-- Read the meta-attributes. `target-role` has an effect only if it is `Stopped`, as the resource is not promotable; whether the cluster is
in maintenance is not looked at here.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (with `unpack_stickiness` and `get_target_role`) -/
def readSettings (health : HealthScores) (metaTable : Table) : Settings :=
  let value (name : String) : Attr := metaTable.lookup name.toList
  let managed := value "is-managed"
  { isManaged := managed = none || isNamed managed "default" || isTrue managed
    maintenance := isTrue (value "maintenance")
    stopped := isNamed (value "target-role") "Stopped"
    stickiness := if isNamed (value "resource-stickiness") "default" then 0
      else (parseScore health ((value "resource-stickiness").map String.ofList) 0).2
    threshold := readThreshold health (value "migration-threshold")
    timeout := readFailureTimeout (value "failure-timeout")
    allowUnhealthy := isTrue (value "allow-unhealthy-nodes") }

/-! ## Failures -/

/-- Take a prefix that matches the ID of a resource, in which `.` matches any character. The rest, if there is such a prefix.

upstream: lib/pengine/failcounts.c:generate_fail_regex @ Pacemaker-2.1.11 (and the C library's `regexec`) -/
def dropMatch : (id text : List Char) → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: id, c :: text => if p = '.' || p = c then dropMatch id text else none

/-- The rest of an attribute's name after the ID is that of an operation: `#`, something, `_` and digits.

upstream: lib/pengine/failcounts.c:generate_fail_regex @ Pacemaker-2.1.11 (its `op_pattern`) -/
def isOperationPart : List Char → Bool
  | '#' :: rest =>
    let digits := rest.reverse.takeWhile Char.isDigit
    match rest.reverse.dropWhile Char.isDigit with
    | '_' :: _ :: _ => !digits.isEmpty
    | _ => false
  | _ => false

/-- The name of a node attribute is one of those that are made of the prefix, the ID of a resource and an operation.

upstream: lib/pengine/failcounts.c:generate_fail_regexes @ Pacemaker-2.1.11 (for a resource that is no clone and a feature set of
3.0.13 or later; `regexec` in `update_failcount_for_attr`) -/
def matchesFailure (kind : String) (id name : List Char) : Bool :=
  ((dropMatch kind.toList name).bind (dropMatch id)).any isOperationPart

/-- The fail counts of a resource among the attributes of a node, without those that cannot be read.

upstream: lib/pengine/failcounts.c:update_failcount_for_attr @ Pacemaker-2.1.11 -/
def failCounts (health : HealthScores) (id : List Char) (attributes : Table) : List Int :=
  attributes.filterMap fun (name, value) =>
    if matchesFailure "fail-count-" id name then
      match parseScore health (some (String.ofList value)) 0 with
      | (.ok, count) => some count
      | _ => none
    else none

/-- The time of the last failure of a resource, 0 if none is recorded.

upstream: lib/pengine/failcounts.c:update_failcount_for_attr @ Pacemaker-2.1.11 (its `last_failure`) -/
def lastFailure (id : List Char) (attributes : Table) : Int :=
  attributes.foldl (fun last (name, value) =>
    if !matchesFailure "fail-count-" id name && matchesFailure "last-failure-" id name then
      match scanLL value with
      | .ok t => max last t
      | _ => last
    else last) 0

/-- The failures that count: none once more than the timeout has passed since the last one.

upstream: lib/pengine/failcounts.c:pe_get_failcount @ Pacemaker-2.1.11 (with `pcmk__fc_effective`) -/
def effectiveFailures (total last timeout now : Int) : Int :=
  if total > 0 ∧ last > 0 ∧ timeout ≠ 0 ∧ now > last + timeout then 0 else total

/-- How many failures of a resource on a node count. The attributes are added in the order of the list; upstream it is that of a
hash table, so the answer is upstream's only if the order does not matter.

upstream: lib/pengine/failcounts.c:pe_get_failcount @ Pacemaker-2.1.11 (for a resource that is no container and has no operation
with `on-fail=block`) -/
def failcount (health : HealthScores) (id : List Char) (timeout : Int) (now : Time) (attributes : Table) : Int :=
  effectiveFailures ((failCounts health id attributes).foldl addScores 0) (lastFailure id attributes) timeout
    (sinceEpoch now)

end PcmkVerif.Model.Placement
