-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Version

/-!
# The replicated CIB: expected properties (a trial)

Statements of what somebody who runs a cluster would take for granted of the CIB, though the
documentation of Pacemaker, as far as we know, does not say it, or says only a part of it (which
the docstrings quote). They are **this project's expectations**: they rest on general reasons (a
change that two nodes made should not come undone on one of them), have no authority, and were not
approved by the maintainer. That
Pacemaker violates one is therefore an observation, and no proof of a bug. They are kept apart

* from the specification (`PcmkVerif.Spec`), which rests on the documentation and is recorded in
  `spec.lock`; and
* from the design properties (`PcmkVerif.Model.Cib.Design`), which say what the C code does. An
  expected property says what it should do, and may well be false of it.

Each says what harm its violation does, and under which faults it is expected. The properties are
the definitions with the prefix `expect`. Like the design properties they do not import the model of
the copies: `PcmkVerif.Proofs.CibExpect` relates the two, `PcmkVerif.Model.Cib.Properties` decides
two of them for explorations, and `testbed/expect_cib.py` looks for violations of two of them in
the logs of the test bed ("Expected properties" in `docs/METHODOLOGY.md`).
-/

namespace PcmkVerif.Model.Cib.Expect

/-- One request of a client or daemon processed by one CIB manager, seen from outside.

* `before`, `after`: the version of its CIB; `contentBefore`, `contentAfter`: the rest of it;
* `ok`: whether the request succeeded;
* `asksConfig`: whether the request, or for a transaction one of the requests in it, changes the
  configuration section of the CIB it is applied to;
* `givesVersion`: whether the request itself brings a version (a replacement of the whole CIB, one
  that writes the version attributes) or is one that counts the version by definition (an erase
  or an upgrade).

upstream: none (what our expectations are about) -/
structure Processed (Content : Type) where
  before : Version
  after : Version
  contentBefore : Content
  contentAfter : Content
  ok : Bool
  asksConfig : Bool
  givesVersion : Bool

/-- **A request that fails has no effect**: neither the version nor the contents change.

Expected under every fault, for every request. The harm: whoever reads the failure repeats the
request or gives it up, and is wrong about the CIB in both cases.

Example: a `cib_create` of two elements, the second of which exists, that fails and leaves the
CIB as it was satisfies it; one that fails and leaves the first element there violates it.

For transactions, the documentation of the library's interface says as much (`end_transaction` in
include/crm/cib/cib_types.h: "If a request fails, the transaction and working CIB copy are
discarded, and an error is returned"). That it holds for every request is our expectation.

upstream: none (an expectation of ours, beyond the documentation) -/
def expectFailureKeeps {Content : Type} (p : Processed Content) : Prop :=
  p.ok = false → p.after = p.before ∧ p.contentAfter = p.contentBefore

/-- **`epoch` rises only for a change of the configuration that the request makes.** The
documentation says that `epoch` is incremented every time the configuration section is updated; the
converse is our expectation.

Expected under every fault, for a request that does not bring a version itself. The harm: nodes
take the CIB with the higher `epoch` for the newer configuration, so one that rose without a
change can win over a real change made elsewhere.

Example: a transaction that sets an attribute in the status section and counts `num_updates`
satisfies it, and so does one that sets an option and counts `epoch`; one that sets only an
attribute in the status section and counts `epoch` violates it.

upstream: none (an expectation of ours, not in the documentation) -/
def expectEpochAsked {Content : Type} (p : Processed Content) : Prop :=
  p.givesVersion = false → p.before.epoch < p.after.epoch → p.asksConfig = true

/-- A copy of the whole CIB of a peer (another node) that a CIB manager takes in place of its own.

* `before`, `after`: the contents of the receiver's CIB, element by element, before and after;
* `sender`: those of the sender's CIB at the moment the receiver takes the copy, which may have
  changed since the copy was made;
* `ahead`: the sender runs, can communicate with the receiver, and its CIB is the one it copied or
  what became of that by later changes (not an older one it started from after a crash).

upstream: none (what our expectations are about) -/
structure Taken (Key Val : Type) where
  before : Key → Option Val
  after : Key → Option Val
  sender : Key → Option Val
  ahead : Prop

/-- **A copy undoes nothing that its sender has as well**: where the receiver and the sender agree
on an element (its value, or that it is not there), the receiver still has it so after taking
the sender's copy.

What is meant is a change that both nodes applied and the copy lacks. Expected under every fault.
The harm: the change, whose client may have been told that it succeeded, is gone on one of them,
although no request undid it and the other still has it.

It says nothing of a change that the sender does not have. That leaves out what is lost by design,
the changes of the side of a partition whose CIB is replaced at the merge; but also losses that
are not by design, as when a node that lost a change to such a copy, or in a crash, later replaces
the CIBs of the peers that still have it.

The statement compares elements, which stand for the changes that made them, so it is stricter
than what is meant where they agree for another reason: two changes that set the same value, one
of which the receiver made alone or has yet to process after the copy; or an element that neither
has because both discarded their status section at a start. A violation is therefore to be read
before anything is concluded from it.

Example: a node that restarted from an old CIB applies a client's change together with its peers
and then takes a copy that a peer made after the change: it satisfies this. If the copy was made
before the change and lacks it, the node loses what both had applied, which violates it. That the
receiver later gets the change back, by another copy, does not matter.

upstream: none (an expectation of ours, not in the documentation) -/
def expectNotRolledBack {Key Val : Type} (t : Taken Key Val) : Prop :=
  t.ahead → ∀ k, t.before k = t.sender k → t.after k = t.before k

/-- The copies of the CIB in one part of the cluster that can communicate.

* `members`: its nodes whose CIB manager runs;
* `quiet`: no message is on its way, no join or election is in progress, and no request or fault
  comes any more;
* `later n`: the CIB of node `n` after the primary CIB manager has compared the digests of the
  copies a few times (at most one time more than there are nodes), with what follows from it.

upstream: none (what our expectations are about) -/
structure Quiet (Node Cib : Type) where
  members : List Node
  quiet : Prop
  later : Node → Cib

/-- **The copies come to agree by themselves**: when nothing else happens any more, a few
comparisons of digests leave every member with the same CIB.

The documentation supports the aim: "Pacemaker immediately synchronizes changes to all active
members of the cluster. To reduce bandwidth, the cluster only broadcasts the incremental updates
that result from your changes and uses checksums to ensure that each copy is consistent"
(*Pacemaker Administration*, `configuring.rst`). That this holds after any fault, and within so many
comparisons, is our expectation.

Close to `PcmkVerif.Spec.Cib.Agreement`, which is conditioned on a cluster that nothing would change
any more, and so says nothing of one whose copies would change at every comparison. This
one expects that the cluster gets there, and soon. Expected after any faults, once they are over,
within each part. The harm: the scheduler works from the DC's copy, and tools on other nodes show
another, until something else happens to repair it.

Example: a node that missed updates and gets the primary's copy after the next comparison satisfies
it; a primary that is behind, and whose copies its peers refuse at every comparison, violates it.

upstream: none (an expectation of ours, beyond the documentation) -/
def expectConverges {Node Cib : Type} (q : Quiet Node Cib) : Prop :=
  q.quiet → ∀ n ∈ q.members, ∀ m ∈ q.members, q.later n = q.later m

end PcmkVerif.Model.Cib.Expect
