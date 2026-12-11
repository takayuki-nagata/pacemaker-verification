-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# The attribute manager

What the documentation of Pacemaker 2.1.11 says about the attribute manager
(`pacemaker-attrd`), which holds the transient and private node attributes:

* *Pacemaker Administration*, "Manage Node Attributes, Cluster Options and Defaults with
  crm_attribute and attrd_updater": "However a transient node attribute is set, it is
  synchronized between the CIB and the attribute manager, on all nodes."
* `attrd_updater --help`, option `--wait`: "'local' (wait until the change has propagated
  to where a local query will return the request value, or the value set by a later
  request), or 'cluster' (wait until the change has propagated to where a query anywhere
  on the cluster will return the requested value, or the value set by a later request)."
  `--query` "Query the attribute's value from pacemaker-attrd".

The statements below are about what a client can observe: the answers of queries on the
nodes. They are parameterized by the types of nodes, attribute names and values, so that
they do not depend on a model. The CIB is not observed here.

The environment is assumed to be correct where Pacemaker relies on it (see "Fault model"
in `docs/METHODOLOGY.md`): corosync agrees on the membership and delivers the messages
within one membership in one order to every member (`DeliveryAgreed`).
-/

namespace PcmkVerif.Spec.Attrd

/-- What the clients can observe of the attribute manager at one moment, within one part of
the cluster that can communicate.

* `members`: the nodes of that part whose attribute manager runs;
* `query n a h`: the answer of `attrd_updater --query --name a --node h` run on node `n`,
  `none` when the attribute has no value for `h` there;
* `settled`: no message is on its way and no fault is in progress, so nothing more will
  happen without a new request or fault.

A statement conditioned on `settled` says nothing of a model that never settles: an
exploration that checks one must also show that it reached settled states. -/
structure Snapshot (Node Attr Value : Type) where
  members : List Node
  query : Node → Attr → Node → Option Value
  settled : Prop

/-- Once the cluster has settled, every member answers every query alike. The quote is
about the CIB and the attribute manager "on all nodes"; this reads into it that the
attribute managers of all nodes agree, for every attribute (private ones, which the CIB does
not hold, included). -/
def Agreement {Node Attr Value : Type} (s : Snapshot Node Attr Value) : Prop :=
  s.settled →
    ∀ n ∈ s.members, ∀ m ∈ s.members, ∀ (a : Attr) (h : Node), s.query n a h = s.query m a h

/-- A request of a client to set (`some v`) or to delete (`none`) the value of attribute
`attr` for node `host`. `id` numbers the requests, each with its own, in the order the
clients issued them.

`attrd_updater --delete` says it "will instead set its value to the empty string"; the
statements identify an empty value with no value. Since `Reflects` accepts the value of any
later request, two requests with the same value cannot be told apart: a model should give
every request that sets a value a value of its own. Deletions all share `none`, as does a
value never set, so an answer `none` reflects any request when a later deletion exists. -/
structure Request (Node Attr Value : Type) where
  id : Nat
  attr : Attr
  host : Node
  value : Option Value

/-- `answer` is the value that `r` requested, "or the value set by a later request" among
`requests` (the requests the clients have issued) of the same attribute and node. -/
def Reflects {Node Attr Value : Type} (requests : List (Request Node Attr Value))
    (r : Request Node Attr Value) (answer : Option Value) : Prop :=
  answer = r.value ∨
    ∃ r' ∈ requests, r.id < r'.id ∧ r'.attr = r.attr ∧ r'.host = r.host ∧ answer = r'.value

/-- What `--wait=local` guarantees when the command for `r`, run on node `n`, returns
success: a query on `n` returns the requested value or that of a later request. -/
def WaitLocal {Node Attr Value : Type} (s : Snapshot Node Attr Value)
    (requests : List (Request Node Attr Value)) (r : Request Node Attr Value) (n : Node) :
    Prop :=
  Reflects requests r (s.query n r.attr r.host)

/-- What `--wait=cluster` guarantees when the command for `r` returns success: a query on
any member returns the requested value or that of a later request. `s` is taken when the
command returns, among the nodes that can then communicate with the node it ran on, so a
node that joined since the request counts too. -/
def WaitCluster {Node Attr Value : Type} (s : Snapshot Node Attr Value)
    (requests : List (Request Node Attr Value)) (r : Request Node Attr Value) : Prop :=
  ∀ n ∈ s.members, WaitLocal s requests r n

/-- What `--wait=cluster` guarantees when the membership holds still, a weaker reading of
`WaitCluster`: a query on each member that was *stable* returns the requested value or that
of a later request, provided the node `r` sets the value for was stable too. A node is
stable (`stable n`) when, from the moment the request reached the attribute manager until
the command returned, it was a member of the part of the node the command ran on, and its
attribute manager ran throughout without restarting.

This leaves out what a change of membership during the wait may do: a node that joins sees
the value only when the writer synchronizes it, a respawned attribute manager starts empty,
and the values of a node that leaves are removed ("Transient node attributes are erased when
the node leaves the cluster", *Pacemaker Administration*, "Upgrading"; the attribute
manager removes its private attributes too). `WaitCluster` still states the documentation's
words; a run that violates it and satisfies this statement shows how far the documented
guarantee reaches under such changes.

`stable` is a parameter: the statement means what it says only with the set of stable nodes
that a model keeps, which is then part of what a claim about it trusts. For a value of a
node that is not a cluster node (a Pacemaker Remote node), `stable r.host` is false and the
statement says nothing. -/
def WaitClusterStable {Node Attr Value : Type} (s : Snapshot Node Attr Value)
    (requests : List (Request Node Attr Value)) (r : Request Node Attr Value)
    (stable : Node → Prop) : Prop :=
  stable r.host → ∀ n ∈ s.members, stable n → WaitLocal s requests r n

/-- The assumption about corosync's delivery within one membership: the messages each
member has delivered in that membership (`delivered n`, in the order of delivery) are a
prefix of one common sequence. It states only the agreed order; what corosync guarantees
besides (no duplicates, only messages that were sent, every member delivering its own,
virtual synchrony across membership changes) is left out, which assumes less. A
counterexample of a model that needs a delivery corosync rules out is therefore classified
as not a bug. -/
def DeliveryAgreed {Node Message : Type} (members : List Node)
    (delivered : Node → List Message) : Prop :=
  ∃ common : List Message, ∀ n ∈ members, delivered n <+: common

end PcmkVerif.Spec.Attrd
