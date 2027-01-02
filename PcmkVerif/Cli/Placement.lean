-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Cli.Rule
import PcmkVerif.Model.Placement

/-!
# `pcmk-model`: the requests of placement

Operations (`PcmkVerif.Model.Placement`), for a single primitive resource:

    placement_assign    {"now": T, "clock": int, "options": O, "nodes": [N], "id": string, "params": object, "meta": object,
                         "active": string|null, "locations": [L]}
                                       -> {"node": string|null, "scores": object, "recheck": int}
    placement_failcount {"now": T, "id": string, "timeout": string|null, "attributes": object}  -> int
    placement_meta      {"now": T, "clock": int, "xml": object, "own": [B], "defaults": [B]}
                                       -> {"table": object, "recheck": int}

where `T`, `clock`, `B` and attributes are as in `PcmkVerif.Cli.Rule`. `O` is `{"symmetric", "stop_all", "maintenance", "fencing",
"device", "strategy", "base", "red", "yellow", "green"}`: five truth values (`device` is whether there is a fence device), and the
attributes `node-health-...`. `N` is `{"name", "id", "score", "online", "standby", "maintenance", "shutdown", "unclean",
"attributes"}`: two texts, an attribute, five truth values, and an object of texts. `params` and `meta` are the instance
attributes and the meta-attributes of the resource, and `active` the name of the node where it is active. `L` is `{"pattern",
"node", "score", "role", "discovery", "rules"}`: `null` or `{"text", "matched", "submatches"}`, four attributes, and a list of
`{"score", "score_attribute", "role", "rule"}`, three attributes and a condition that is a rule. `matched` and `submatches` say
whether and where the pattern, without a `!` at its beginning, matches the ID.

`scores` has for each node in the table of allowed nodes its score and its discovery mode, as a list of the two. `recheck` is in
seconds since the epoch, 0 for none. `xml` are the XML attributes of the resource.

`unsupported`: what is so for rules, for any of the nodes; health attributes or fail counts of which the sum depends on the
order; the ID of a resource that has other characters than letters, digits, `.`, `-` and `_`; names and IDs of nodes that differ only in
the case of letters, or are empty; node attributes that change the state of a node or are made up by Pacemaker; some meta-attributes that the model leaves
out; the time of a last failure beyond the range of dates; a template.
-/

namespace PcmkVerif.Cli

open Lean (Json)
open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule PcmkVerif.Model.Placement

def boolArg (j : Json) (k : String) : Handler Bool := do
  match (← field j k).getBool? with
  | .ok b => pure b
  | .error _ => throw (.error s!"{k}: a truth value expected")

/-- Whether scores have the same sum in every order: one of them is `-INFINITY`, or no partial sum reaches it and either none reaches
`INFINITY`, or what does stays there. -/
def orderFree (scores : List Int) : Bool :=
  let below := (scores.filter (· < 0)).sum
  let above := (scores.filter (· > 0)).sum
  scores.contains (-scoreInfinity) || (below > -scoreInfinity &&
    (above < scoreInfinity || below = 0 || scores.contains scoreInfinity)) || above = 0

def requireId (id : List Char) : Handler Unit :=
  requireSupported (!id.isEmpty && id.all fun c => c.isAlphanum || ['.', '-', '_'].contains c) "id: an unusual character"

def requireFailures (health : HealthScores) (id : List Char) (attributes : Table) : Handler Unit := do
  requireSupported (orderFree (failCounts health id attributes)) "fail counts whose sum depends on the order"
  requireSupported (lastFailure id attributes < 253402300800) "a last failure after the year 9999"

/-- Meta-attributes that would have an effect which the model leaves out. -/
def requireMeta (names : List (List Char)) : Handler Unit :=
  requireSupported (!["remote-node", "container", "container-attribute-target", "requires", "multiple-active",
    "template"].any fun name => names.contains name.toList) "a meta-attribute that is not modelled"

def nodeOf (j : Json) : Handler Node := do
  let attributes ← entriesArg j "attributes"
  requireSupported (!["standby", "maintenance", "shutdown", "terminate", "site-name", "resource-discovery-enabled", "#uname",
    "#id", "#is_dc", "#kind", "#cluster-name", "#site-name"].any fun name => (attributes.lookup name.toList).isSome)
    "a node attribute that is not modelled"
  let text (k : String) : Handler String := return String.ofList (← textArg j k)
  pure { name := ← text "name", id := ← text "id", score := ← attrArg j "score", online := ← boolArg j "online",
         standby := ← boolArg j "standby", maintenance := ← boolArg j "maintenance", shutdown := ← boolArg j "shutdown",
         unclean := ← boolArg j "unclean", attributes := takeValues attributes }

/-- A rule of a location constraint, which is supported on every node. -/
def locationRuleOf (c : Context) (id : Attr) (submatches : List (Int × Int)) (j : Json) : Handler LocationRule := do
  let rule := Json.mkObj [("rule", ← field j "rule")]
  let condition ← conditionOf c.clock { now := c.now } 8 rule
  for n in c.nodes do
    discard (conditionOf c.clock (c.input id submatches n) 8 rule)
  pure { score := ← attrArg j "score", scoreAttribute := ← attrArg j "score_attribute", role := ← attrArg j "role", condition }

def locationOf (c : Context) (j : Json) : Handler Location := do
  let target ← match ← field j "pattern" with
    | .null => pure Target.resource
    | p => pure (Target.pattern (← textArg p "text") (← boolArg p "matched") (← submatchesArg p (some c.id)))
  let (id, submatches) := (target.select c.id).getD (none, [])
  pure { target, node := ← attrArg j "node", score := ← attrArg j "score", role := ← attrArg j "role",
         discovery := ← attrArg j "discovery", rules := ← (← arrayArg j "rules").mapM (locationRuleOf c id submatches) }

/-- The XML attributes of the resource in the requests that do not give them. -/
def plainResource (id : List Char) : Table :=
  [("id".toList, id), ("class".toList, "ocf".toList), ("provider".toList, "pacemaker".toList), ("type".toList, "Dummy".toList)]

def situationArg (input : Json) : Handler Situation := do
  let o ← field input "options"
  let health : HealthOptions := { strategy := ← attrArg o "strategy", base := ← attrArg o "base", red := ← attrArg o "red",
                                  yellow := ← attrArg o "yellow", green := ← attrArg o "green" }
  let nodes ← (← arrayArg input "nodes").mapM nodeOf
  for keys in [nodes.map (·.name.toLower), nodes.map (·.id.toLower)] do
    requireSupported (keys.eraseDups.length = keys.length && !keys.contains "") "nodes with equal or empty names or IDs"
  let id ← textArg input "id"
  requireId id
  let pairs ← entriesArg input "meta"
  requireMeta (pairs.map (·.1))
  let now ← timeArg input "now"
  let clock ← clockArg input
  let own : Block := { element := "meta_attributes".toList, pairs := pairs.map fun (k, v) => (some k, some v) }
  let some (metaTable, _) := metaAttributes clock now (plainResource id) [own] []
    | throw (.unsupported "an evaluation that never ends")
  requireInterval (metaTable.lookup "failure-timeout".toList)
  let colours := healthScores health
  for n in nodes do
    requireSupported (orderFree (healthBase (readStrategy health.strategy) (optionScore health.base 0) ::
      healthValues colours n.attributes)) "health whose sum depends on the order"
    requireFailures colours id n.attributes
  let active := (← attrArg input "active").map String.ofList
  unless active.all fun a => nodes.any (·.name = a) do throw (.error "active: no such node")
  let s : Situation := { clock, now, symmetric := ← boolArg o "symmetric", stopAll := ← boolArg o "stop_all",
                         maintenance := ← boolArg o "maintenance", fencing := ← boolArg o "fencing",
                         device := ← boolArg o "device", health, nodes, id, parameters := takeValues (← entriesArg input "params"),
                         metaTable, active }
  pure { s with locations := ← (← arrayArg input "locations").mapM (locationOf s.context) }

def discoveryName : Discovery → String
  | .always => "always"
  | .never => "never"
  | .exclusive => "exclusive"

def tableJson (table : Table) : Json :=
  Json.mkObj (table.map fun (name, value) => (String.ofList name, Json.str (String.ofList value)))

/-- Run one operation on placement on its input. -/
def placementOp (op : String) (input : Json) : Handler Json := do
  match op with
  | "placement_assign" =>
    match (← situationArg input).schedule 0 with
    | none => throw (.unsupported "an evaluation that never ends")
    | some r =>
      let scores := r.table.map fun (name, e) => (name, Json.arr #[Json.num e.score, Json.str (discoveryName e.discovery)])
      pure (Json.mkObj [("node", r.node.elim .null Json.str), ("scores", Json.mkObj scores), ("recheck", Json.num r.recheck)])
  | "placement_failcount" =>
    let id ← textArg input "id"
    requireId id
    let attributes := takeValues (← entriesArg input "attributes")
    requireFailures {} id attributes
    let timeout ← attrArg input "timeout"
    requireInterval timeout
    pure (Json.num (failcount {} id (readFailureTimeout timeout) (← timeArg input "now") attributes))
  | "placement_meta" =>
    let xml ← entriesArg input "xml"
    let now ← timeArg input "now"
    let clock ← clockArg input
    let given : RuleInput := { now, standard := xml.lookup "class".toList, provider := xml.lookup "provider".toList,
                               agent := xml.lookup "type".toList }
    let blocks (k : String) : Handler (List Block) := do (← arrayArg input k).mapM (blockOf clock given)
    let (own, defaults) := (← blocks "own", ← blocks "defaults")
    requireMeta (xml.map (·.1) ++ (own ++ defaults).flatMap fun b => b.pairs.filterMap (·.1))
    match metaAttributes clock now xml own defaults with
    | none => throw (.unsupported "an evaluation that never ends")
    | some (table, recheck) => pure (Json.mkObj [("table", tableJson table), ("recheck", Json.num recheck)])
  | _ => throw (.unsupported s!"unknown operation: {op}")

end PcmkVerif.Cli
