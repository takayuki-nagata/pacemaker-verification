-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Score

/-!
# Rules: blocks of options, and which of them gives a value

What *Pacemaker Explained* (2.1.11) says in "Using Rules to Define Options" about elements that hold `nvpair`
elements and may have a `rule` and a `score`.

Of the options of a resource ("Using Rules to Control Resource Options"):

* "Multiple `instance_attributes` elements are evaluated from highest score to lowest. If not supplied, the score
  defaults to zero. Objects with equal scores are processed in their listed order. If an `instance_attributes`
  object has no rule or a satisfied `rule`, then for any parameter the resource does not yet have a value for, the
  resource will use the value defined by the `instance_attributes`."

Of the options of the cluster ("Using Rules to Control Cluster Options"):

* "Controlling cluster options is achieved in much the same manner as specifying different resource options on
  different nodes";
* "The `cluster_property_set` with an `id` set to "cib-bootstrap-options" will *always* have the highest priority,
  regardless of any scores. Therefore, rules in another `cluster_property_set` can never take effect for any
  properties listed in the bootstrap set."

Two readings of ours. A bootstrap set with a rule that is not satisfied gives no value, and another set may: taken by
the letter, "can never take effect for any properties listed" would forbid that, but it is said of a set that has the
highest priority, and a set comes into question at all only if it has no rule or a satisfied one. And "much the same manner"
carries over the order of scores and what an unsatisfied rule means, on which the example of that section and "regardless
of any scores" rest, and the default of zero, for which there are only those words; but not the order of equal scores,
of which nothing there speaks.

Left open, because the documentation does not say it: which of two `cluster_property_set` elements with the same score
gives the value; which value counts if one block has two of the same name; what the value `#default` means, which
Pacemaker treats in a way of its own; which of two `meta_attributes` with the same score comes first (that the higher
score wins an example shows, which is not stated here either), and all of this for `utilization`; what becomes of
values that there are before any block is looked at, for example those of a template or of `rsc_defaults`; and an
element that is there twice, by `id-ref`.

Whether a rule is satisfied is the matter of `PcmkVerif.Spec.Rule.IsRuleEvaluator`, and how a score is read that of
`PcmkVerif.Spec.IsScoreParser`.
-/

namespace PcmkVerif.Spec.Rule

/-- An element with options: an `instance_attributes` or a `cluster_property_set`. `rule` is whether its rule is
satisfied, `none` if it has no rule; `values` are the names and values of its `nvpair` elements. -/
structure Block where
  id : String
  score : Option Int := none
  rule : Option Bool := none
  values : List (String × String)

/-- The score, which defaults to zero. -/
def Block.rank (b : Block) : Int := b.score.getD 0

/-- The block has no rule or a satisfied one. -/
def Block.Applies (b : Block) : Prop := b.rule ≠ some false

/-- The block applies and has a value of that name. -/
def Block.Offers (b : Block) (name : String) : Prop := b.Applies ∧ ∃ value, (name, value) ∈ b.values

/-- The blocks are ones of which the documentation says what they give: each has its own ID, its score is one, it has
no name twice, and no value is `#default`, in upper or lower case. -/
def ValidBlocks (blocks : List Block) : Prop :=
  (blocks.map Block.id).Nodup ∧
  ∀ b ∈ blocks, (∀ s ∈ b.score, InRange s) ∧ (b.values.map Prod.fst).Nodup ∧
    ∀ p ∈ b.values, p.2.toLower ≠ "#default"

/-- The value that the blocks of a resource give to a name: that of a block which applies, where those listed before it
that offer the name have a lower score, and those after it no higher one. -/
def GivesAttribute (blocks : List Block) (name value : String) : Prop :=
  ∃ before b after, blocks = before ++ b :: after ∧ b.Applies ∧ (name, value) ∈ b.values ∧
    (∀ c ∈ before, c.Offers name → c.rank < b.rank) ∧ (∀ c ∈ after, c.Offers name → c.rank ≤ b.rank)

/-- `read blocks name` is the value of an instance attribute as documented, for the `instance_attributes` elements of a
resource in their listed order.

Of two blocks without a score and without a rule, the first with `port=1` and the second with `port=2`, it allows `1` and
forbids `2`. With `score="5"` on the second it is the other way round, unless the second has a rule that is not satisfied. -/
def IsAttributeReader (read : List Block → String → Option String) : Prop :=
  ∀ blocks, ValidBlocks blocks → ∀ name,
    (∀ value, GivesAttribute blocks name value → read blocks name = some value) ∧
    ((∀ b ∈ blocks, ¬ b.Offers name) → read blocks name = none)

/-- The ID of the `cluster_property_set` that comes before all others. -/
def bootstrapId : String := "cib-bootstrap-options"

/-- A value that the `cluster_property_set` elements may give to a name: that of the bootstrap set if it offers one, or else
that of a block with the highest score of those that do. There is more than one only if several have that score. -/
def MayGiveOption (blocks : List Block) (name value : String) : Prop :=
  ∃ b ∈ blocks, b.Applies ∧ (name, value) ∈ b.values ∧
    ∀ c ∈ blocks, c.Offers name → b.id = bootstrapId ∨ (c.id ≠ bootstrapId ∧ c.rank ≤ b.rank)

/-- `read blocks name` is the value that is set for a cluster option as documented, for the `cluster_property_set`
elements; `none` means that none is set, and so the option has its default.

If the bootstrap set has `enable-acl=true` and another one, with `score="1000"`, `enable-acl=false`, it allows `true` and
forbids `false`. Of two others with the same score it allows the value of either, but not that of one with a lower score, nor
none. That every part of Pacemaker that reads an option is meant is our reading of "always". -/
def IsOptionReader (read : List Block → String → Option String) : Prop :=
  ∀ blocks, ValidBlocks blocks → ∀ name,
    ((∃ b ∈ blocks, b.Offers name) → ∃ value, MayGiveOption blocks name value ∧ read blocks name = some value) ∧
    ((∀ b ∈ blocks, ¬ b.Offers name) → read blocks name = none)

end PcmkVerif.Spec.Rule
