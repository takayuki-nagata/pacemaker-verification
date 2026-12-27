-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of the model of the replicated CIB (PcmkVerif.Model.Cib): the steps of one node, and
-- runs of a cluster of three replayed event by event (a merge and its join, the path of finding
-- F-0010, the repair by a ping, a node that starts from an older CIB on disk), run by
-- tests/scripts/test_cib_model_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Explore
import PcmkVerif.Model.Cib

open PcmkVerif.Model
open PcmkVerif.Model.Cib

/-! ## One node -/

def k0 : Key := ⟨false, 0, false⟩
def s0 : Key := ⟨true, 0, false⟩
def v (a e n : Int) : Version := ⟨a, e, n⟩

-- A change of the configuration counts `epoch` and resets `num_updates`; of the status,
-- `num_updates`; setting the value an element has changes nothing.
#guard applyModify { version := v 0 1 4 } k0 7 == ({ version := v 0 2 0, content := [(k0, 7)] }, true)
#guard applyModify { version := v 0 1 4 } s0 7 == ({ version := v 0 1 5, content := [(s0, 7)] }, false)
#guard applyModify { version := v 0 1 4, content := [(k0, 7)] } k0 7 ==
  ({ version := v 0 1 4, content := [(k0, 7)] }, false)
-- Contents stay sorted: configuration first.
#guard setKey k0 1 (setKey s0 2 []) == [(k0, 1), (s0, 2)]
#guard setKey ⟨false, 1, false⟩ 3 (setKey k0 1 []) == [(k0, 1), (⟨false, 1, false⟩, 3)]

-- A daemon's request: counted once however many elements it sets or removes, as a
-- change of the configuration when that section changed; one that changes nothing (setting
-- the values the elements have, removing what is not there) leaves the version.
def s1 : Key := ⟨true, 1, false⟩
#guard applyPatch { version := v 0 1 4 } [(s0, some 1), (s1, some 2)] ==
  ({ version := v 0 1 5, content := [(s0, 1), (s1, 2)] }, false)
#guard applyPatch { version := v 0 1 4, content := [(s0, 1), (s1, 2)] } [(s0, none), (s1, some 2)] ==
  ({ version := v 0 1 5, content := [(s1, 2)] }, false)
#guard applyPatch { version := v 0 1 4, content := [(s1, 2)] } [(s0, none), (s1, some 2)] ==
  ({ version := v 0 1 4, content := [(s1, 2)] }, false)
#guard applyPatch { version := v 0 1 4 } [(k0, some 1), (s0, some 1)] ==
  ({ version := v 0 2 0, content := [(k0, 1), (s0, 1)] }, true)
-- A transaction counts each request that changes the working copy, then once more for the
-- commit; one whose requests change nothing leaves the version.
#guard applyTransaction { version := v 0 1 4 } [[(s0, some 1)]] ==
  ({ version := v 0 1 6, content := [(s0, 1)] }, false)
#guard applyTransaction { version := v 0 1 4 } [[(s0, some 1)], [(s1, some 2)]] ==
  ({ version := v 0 1 7, content := [(s0, 1), (s1, 2)] }, false)
#guard applyTransaction { version := v 0 1 4, content := [(s0, 1)] } [[(s0, some 1)], [(s1, none)]] ==
  ({ version := v 0 1 4, content := [(s0, 1)] }, false)
#guard applyTransaction { version := v 0 1 4, content := [(s0, 1)] } [[(s0, some 1)], [(s1, some 2)]] ==
  ({ version := v 0 1 6, content := [(s0, 1), (s1, 2)] }, false)
#guard applyTransaction { version := v 0 1 4 } [[(k0, some 1)]] ==
  ({ version := v 0 3 0, content := [(k0, 1)] }, true)
-- A node applies a daemon's request or transaction broadcast to it and logs the version it
-- reached.
#guard (processRequest { cib := { version := v 0 1 4 }, disk := { version := v 0 1 4 } } 2
  (.patch [(s0, some 1)])).notes == [.applied 2 (v 0 1 5)]
#guard (processRequest { cib := { version := v 0 1 4 }, disk := { version := v 0 1 4 } } 2
  (.transaction [[(s0, some 1)]])).notes == [.applied 2 (v 0 1 6)]

-- A client's replacement: refused when older, counted when it changes the CIB.
#guard applyClientReplace { version := v 0 3 0 } { version := v 0 2 9, content := [(k0, 1)] } == none
#guard applyClientReplace { version := v 0 3 0 } { version := v 0 3 0, content := [(k0, 1)] } ==
  some { version := v 0 4 0, content := [(k0, 1)] }
#guard applyClientReplace { version := v 0 3 0, content := [(k0, 1)] }
    { version := v 0 3 0, content := [(k0, 1), (s0, 2)] } ==
  some { version := v 0 3 1, content := [(k0, 1), (s0, 2)] }
#guard applyClientReplace { version := v 0 3 0 } { version := v 0 3 0 } == some { version := v 0 3 0 }
-- Only the version attributes differ: the document changed, but not the configuration.
#guard applyClientReplace { version := v 0 9 0 } { version := v 1 0 0 } == some { version := v 1 0 1 }

-- A primary sends a copy to the node whose digest differs, if its own CIB has not changed since it
-- asked and the answer is to its last request; CIBs that are alike may have different digests only
-- where the bounds allow it, once for each.
def asked : Node :=
  { cib := { version := v 0 1 4, content := [(s0, 1)] }, disk := { version := v 0 1 4 }, pingSeq := 2,
    pingModified := false }
def otherCib : Cib := { asked.cib with content := [(s0, 2)] }
def sendsCopy (o : Out) : Bool :=
  o.sends == [(some 1, .replace asked.cib)] && o.notes == [.differs 1 (v 0 1 4) (v 0 1 4)]
#guard sendsCopy (processPong asked 1 2 otherCib) && sendsCopy (processPong asked 1 2 asked.cib [] true)
#guard (processPong asked 1 2 asked.cib).sends.isEmpty && (processPong asked 1 2 otherCib [s0]).sends.isEmpty
#guard (processPong asked 1 1 otherCib).sends.isEmpty && (processPong asked 1 1 otherCib).notes.isEmpty
#guard (processPong { asked with pingModified := true } 1 2 otherCib [] true).sends.isEmpty
def digestCompared (reorders : Nat) (c : Cib) (n : Node := asked) : List (Nat × Bool) :=
  let b : Bounds := { nodes := 2, reorders }
  (gen ((initial b).setNode 0 { n with inbox := [.msg 1 (.pong 2 c) true] }) (.deliver 0)).map
    fun (_, t) => (t.budget.reorders, !(t.node 0).outbox.isEmpty)
#guard digestCompared 0 asked.cib == [(0, false)] && digestCompared 1 asked.cib == [(1, false), (0, true)]
#guard digestCompared 0 otherCib == [(0, true)] && digestCompared 1 otherCib == [(1, true)]
#guard digestCompared 1 asked.cib { asked with pingModified := true } == [(1, false)]
-- A takeover as DC may mark the CIB as modified where the bounds say so, or not yet.
def marks (takeoverMarks : Bool) (n : Node) : List Bool :=
  let b : Bounds := { nodes := 2, takeoverMarks }
  (gen ((initial b).setNode 0 n) (.elect 0)).map fun (_, t) => (t.node 0).pingModified
#guard marks false asked == [false] && marks true asked == [false, true]
#guard marks true { asked with pingModified := true } == [true] && marks true { asked with pingSeq := 0 } == [false]

-- The best offer: the first, replaced by a higher one, or an equal one of the DC itself.
#guard bestOffer 2 [(0, v 0 2 0), (1, v 0 2 0)] == some 0
#guard bestOffer 1 [(0, v 0 2 0), (1, v 0 2 0)] == some 1
#guard bestOffer 2 [(0, v 0 2 0), (1, v 0 2 1), (2, v 0 2 1)] == some 2
#guard bestOffer 2 [(0, v 0 9 9), (1, v 1 0 0)] == some 1
#guard bestOffer 0 [] == none

-- A copy of a CIB is taken with its version unless older; equal versions are taken.
def plain : Node := { cib := { version := v 0 2 0, content := [(k0, 1)] }, disk := initialCib }
#guard (processCopy plain 1 { version := v 0 2 0, content := [(k0, 5)] }).node.cib ==
  { version := v 0 2 0, content := [(k0, 5)] }
#guard (processCopy plain 1 { version := v 0 1 9 }).node.cib == plain.cib
#guard (processCopy plain 1 { version := v 0 1 9 }).notes == [.notApplied 1 (v 0 1 9) (v 0 2 0)]

-- A pong of the latest round with another CIB is answered with a copy, else ignored.
def pinger : Node := { plain with pingSeq := 3 }
#guard (processPong pinger 1 3 initialCib).sends == [(some 1, .replace plain.cib)]
#guard (processPong pinger 1 2 initialCib).sends == []
#guard (processPong pinger 1 3 plain.cib).sends == []
#guard (processPong { pinger with pingModified := true } 1 3 initialCib).sends == []

-- A write to disk holds the CIB with num_updates 0.
#guard (writeDisk { plain with cib.version := v 0 2 3, dirty := true }).disk ==
  { version := v 0 2 0, content := [(k0, 1)] }

-- It drops the status section, so writes of one configuration are alike.
#guard (writeDisk { plain with cib.content := [(k0, 1), (s0, 2)] }).disk ==
  (writeDisk { plain with cib.content := [(k0, 1)] }).disk
-- A transaction is to be written to disk whatever it changed, another change of the status
-- section is not, and one of the configuration is.
#guard (processRequest plain 1 (.transaction [[(s0, some 1)]])).node.dirty
#guard (processRequest plain 1 (.transaction [[(k0, some 1)]])).node ==
  { plain with pingModified := true, dirty := true }
#guard !(processRequest plain 1 (.patch [(s0, some 1)])).node.dirty
#guard (processRequest plain 1 (.patch [(k0, some 2)])).node.dirty
-- So is a replacement or a copy that is taken, even one that changes nothing, but not one that
-- is refused as older.
#guard (processRequest plain 1 (.replace plain.cib)).node.dirty &&
  (processCopy plain 1 plain.cib).node.dirty
#guard !(processRequest plain 1 (.replace initialCib)).node.dirty &&
  !(processCopy plain 1 initialCib).node.dirty
-- A node that starts is to write the CIB it read to disk again.
#guard (startFromDisk plain.disk).dirty
-- The attributes of the element `cib` count like the status section, but stay on disk and in memory.
def r0 : Key := ⟨true, 0, true⟩
#guard setKey r0 3 (setKey s1 2 (setKey k0 1 [])) == [(k0, 1), (s1, 2), (r0, 3)] &&
  setKey s1 2 (setKey r0 3 []) == [(s1, 2), (r0, 3)]
#guard applyPatch { version := v 0 1 4 } [(r0, some 1)] ==
  ({ version := v 0 1 5, content := [(r0, 1)] }, false)
#guard (writeDisk { plain with cib.content := [(k0, 1), (s0, 2), (r0, 3)] }).disk.content ==
  [(k0, 1), (r0, 3)]
#guard (startFromDisk { version := v 0 2 3, content := [(k0, 1), (s0, 2), (r0, 3)] }).cib.content ==
  [(k0, 1), (r0, 3)]
-- Starting from disk drops the status section.
#guard (startFromDisk { version := v 0 2 3, content := [(k0, 1), (s0, 2)] }).cib ==
  { version := v 0 2 3, content := [(k0, 1)] }

/-! ## Runs of a cluster of three -/

def b : Bounds := { nodes := 3, modifies := 3, pings := 2, partition := 1, crashReboot := 1 }

/-- Take the events of `ks` in turn, each the first transition of its kind (no drops at a
split), as long as each is enabled. -/
def replay (s : State) : List Kind → Option State
  | [] => some s
  | k :: ks =>
    if (kinds b s).contains k then
      match (gen s k).head? with
      | some (_, t) => replay t ks
      | none => none
    else none

/-- Process every delivery and order every message, the first enabled first, until nothing is
left (or the fuel runs out). -/
def settle (s : State) : Nat → State
  | 0 => s
  | fuel + 1 =>
    match (kinds b s).find? (fun | .deliver _ | .order _ => true | _ => false) with
    | some k => match (gen s k).head? with
      | some (_, t) => settle t fuel
      | none => s
    | none => s

def cibOf (s : State) (n : NodeId) : Cib := (s.node n).cib

def s₀ : State := initial b
instance : Inhabited State := ⟨s₀⟩
#guard s₀.settled && s₀.agree

-- Node 2 parts from 0 and 1, which keep their DC; node 2 has none.
def split : State := (replay s₀ [.partition [0, 1, 2] [2]]).get!
#guard split.parts == [[0, 1], [2]]
#guard split.unjoined == [2]

-- While apart, 0 and 1 change the configuration; node 2 runs its own join.
def apart : State :=
  settle ((replay (settle split 20) [.elect 2, .offer 2 2, .finalize 2, .modify 0 k0 1]).get!) 50
#guard (cibOf apart 0) == { version := v 0 2 0, content := [(k0, 1)] }
#guard (cibOf apart 1) == cibOf apart 0
#guard (cibOf apart 2) == initialCib
#guard apart.settled && apart.agree

-- (a) They merge and node 0 wins the election: its join syncs its CIB to all.
def merged : State := (replay apart [.merge [0, 1] [2]]).get!
#guard merged.unjoined == [0, 1, 2]
def joinedA : State :=
  settle ((replay (settle merged 20) [.elect 0, .offer 0 0, .offer 0 1, .offer 0 2,
    .finalize 0]).get!) 50
#guard joinedA.settled && joinedA.agree
#guard (cibOf joinedA 2) == { version := v 0 2 0, content := [(k0, 1)] }

-- (b) The path of F-0010: node 2, behind, wins the election and asks node 0 for its CIB;
-- node 0 takes the snapshot, and a change from node 1 is ordered before the snapshot's
-- broadcast. Nodes 0 and 1 refuse the snapshot as older than the change; node 2 applies the
-- change to its older CIB and then takes the snapshot at the same version, losing the change.
def joinedB : State :=
  let s := (replay (settle merged 20) [.elect 2, .offer 2 2, .offer 2 0, .offer 2 1,
    .finalize 2, .order 2]).get!
  -- Every node processes the request to sync: node 0 takes its snapshot, which waits in its
  -- outbox, and the others ignore it.
  let s := (replay s [.deliver 0, .deliver 1, .deliver 2]).get!
  -- Node 1's change is ordered before the snapshot.
  let s := (replay s [.modify 1 k0 2, .order 1, .order 0]).get!
  settle s 50
#guard joinedB.settled
#guard (cibOf joinedB 0) == { version := v 0 3 0, content := [(k0, 2)] }
#guard (cibOf joinedB 1) == cibOf joinedB 0
#guard (cibOf joinedB 2) == { version := v 0 2 0, content := [(k0, 1)] }
#guard !joinedB.agree
-- Its ping does not repair it: node 2, the primary, sends its older CIB, which 0 and 1 refuse.
def pingedB : State := settle ((replay joinedB [.ping 2]).get!) 50
#guard pingedB.settled && !pingedB.agree
#guard (cibOf pingedB 0) == cibOf joinedB 0

-- (c) Before any join after the merge, node 0, still primary, requests digests: node 2's
-- differs, and node 0's copy repairs it.
def pingedC : State := settle ((replay (settle merged 20) [.ping 0]).get!) 50
#guard (cibOf pingedC 2) == cibOf pingedC 0
#guard pingedC.agree

-- (d) A node that crashes before writing a change to disk starts from the older CIB, and the
-- join of the DC with it syncs the newer one.
def stale : State :=
  settle ((replay s₀ [.modify 0 k0 1]).get!) 50
#guard (stale.node 2).dirty
#guard (stale.node 2).disk == initialCib
def rebooted : State := (replay stale [.crash 2, .boot 2 [0, 1] true]).get!
#guard (cibOf rebooted 2) == initialCib
-- The join keeps the best offer of the join before it (max_generation_xml), the DC's own.
#guard (rebooted.node 0).join == some { members := [0, 2], best := some (0, initialCib.version) }
def rejoined : State :=
  settle ((replay (settle rebooted 20) [.offer 0 0, .offer 0 2, .finalize 0]).get!) 50
#guard rejoined.settled && rejoined.agree
#guard (cibOf rejoined 2) == { version := v 0 2 0, content := [(k0, 1)] }
-- A write before the crash keeps the change.
def written : State := (replay stale [.write 2, .crash 2, .boot 2 [0, 1] true]).get!
#guard (cibOf written 2) == { version := v 0 2 0, content := [(k0, 1)] }

/-! ## The join -/

-- After the election of node 2, node 0's CIB manager stays primary until its controller
-- demotes it, so that for a while the part has two primaries.
def elected2 : State := (replay (settle merged 20) [.elect 2]).get!
#guard (elected2.node 0).primary && (elected2.node 2).primary
#guard (kinds b elected2).contains (.demote 0)
#guard !((replay elected2 [.demote 0]).get!.node 0).primary

-- A join offered to a node that starts keeps the best offer of the last round (node 0's, from
-- the join of (a)), and offers to the DC again.
#guard ((joinedA.node 0).join.map (·.best)) == some (some (0, v 0 2 0))
def rebootedA : State := (replay joinedA [.crash 2, .boot 2 [0, 1] true]).get!
#guard (rebootedA.node 0).join == some { members := [0, 2], best := some (0, v 0 2 0) }

-- The DC's join goes on without the nodes that part from it, with the best offer it had.
def lossJoin : State :=
  (replay (settle merged 20) [.elect 0, .offer 0 1, .offer 0 2, .crash 2]).get!
#guard (lossJoin.node 0).join ==
  some { members := [0, 1], offered := [(1, v 0 2 0)], best := some (1, v 0 2 0) }
#guard lossJoin.unjoined == []
-- The DC's own offer at the same version wins the tie.
#guard ((replay lossJoin [.offer 0 0]).get!.node 0).join.map (·.best) == some (some (0, v 0 2 0))
#guard (kinds b (replay lossJoin [.offer 0 0]).get!).contains (.finalize 0)

-- The best offer came from node 0, which crashes before the DC (node 2, behind) finalizes:
-- the sync from it would fail, and the part is unjoined for a new join instead.
def lostBest : State :=
  (replay (settle merged 20) [.elect 2, .offer 2 2, .offer 2 0, .offer 2 1, .crash 0]).get!
#guard (lostBest.node 2).join ==
  some { members := [1, 2], offered := [(2, v 0 1 0), (1, v 0 2 0)], best := some (0, v 0 2 0) }
def lostBestFinal : State := (replay lostBest [.finalize 2]).get!
#guard lostBestFinal.unjoined == [1, 2]
#guard (lostBestFinal.node 2).outbox == []
#guard (lostBestFinal.node 2).join == none

-- A node that starts into a part waiting for a full join stays unjoined with it.
#guard (replay merged [.crash 2, .boot 2 [0, 1] true]).get!.unjoined == [0, 1, 2]

instance : Inhabited Event := ⟨{ action := .order 0 }⟩

/-- The steps `settle` takes from `s`. -/
def settleRun (s : State) : Nat → List (State × Event × State)
  | 0 => []
  | fuel + 1 =>
    match (kinds b s).find? (fun | .deliver _ | .order _ => true | _ => false) with
    | some k => match (gen s k).head? with
      | some (e, t) => (s, e, t) :: settleRun t fuel
      | none => []
    | none => []

/-- The copies to all that joins asked for, among the steps `settle` takes from `s`. -/
def copies (s : State) : List (List (NodeId × Version) × Version) :=
  (settleRun s 50).filterMap fun (s, e, t) => joinSync s e t

/-- Whether every step `settle` takes from `s` satisfies `joinHighestB`. -/
def highestDuring (s : State) : Bool :=
  (settleRun s 50).all fun (s, e, t) => joinHighestB s e t

-- The DC's join after a change of membership offers only to the node that joined, as in
-- faults-303 of the test bed. After the join of (a) (best offer node 0's, 0.2.0), the cluster
-- changes the configuration, which node 2 writes to disk (0.3.0), and then the status, which it
-- does not (0.3.1). Node 2 restarts from disk at 0.3.0, newer than the kept best offer and older
-- than the DC's CIB. The DC does not offer to itself again, so node 2's offer becomes the best,
-- and the DC asks node 2 for its CIB. The DC's CIB manager refuses the copy as older, the sync
-- fails, and the join starts again: the next join syncs the newer CIB.
def aheadOfDisk : State :=
  let s := settle ((replay joinedA [.modify 0 k0 2]).get!) 50
  let s := (replay s [.write 2]).get!
  settle ((replay s [.modify 0 s0 3]).get!) 50
#guard (cibOf aheadOfDisk 0).version == v 0 3 1
#guard (aheadOfDisk.node 2).disk.version == v 0 3 0
-- Written after the status changed, the CIB starts again from disk as 0.3.0, not 0.3.1.
#guard (startFromDisk (writeDisk (aheadOfDisk.node 0)).disk).cib.version == v 0 3 0
def joinedOne : State :=
  (replay aheadOfDisk [.crash 2, .boot 2 [0, 1] false, .offer 0 2]).get!
#guard (joinedOne.node 0).join ==
  some { members := [2], offered := [(2, v 0 3 0)], best := some (2, v 0 3 0) }
def askedOne : State := (replay joinedOne [.finalize 0]).get!
#guard ((askedOne.node 0).join.bind (·.syncFrom)) == some 2
#guard (askedOne.node 0).outbox.map (·.2) ==
  [.syncToAll 2 [(0, v 0 3 1), (1, v 0 3 1), (2, v 0 3 0)]]
def failedOne : State := settle askedOne 50
#guard failedOne.unjoined == [0, 1, 2]
#guard (cibOf failedOne 0) == cibOf aheadOfDisk 0
def repairedOne : State :=
  settle ((replay failedOne [.elect 0, .offer 0 0, .offer 0 1, .offer 0 2, .finalize 0]).get!) 50
#guard repairedOne.settled && repairedOne.agree
#guard (cibOf repairedOne 2) == cibOf aheadOfDisk 0
-- With the node's request to join, the DC offers to itself again and its own offer wins.
def joinedBoth : State :=
  (replay aheadOfDisk [.crash 2, .boot 2 [0, 1] true, .offer 0 2, .offer 0 0]).get!
#guard (joinedBoth.node 0).join.map (·.best) == some (some (0, v 0 3 1))
-- A node that starts while the request is pending leaves it pending: node 1 crashes and starts
-- again before node 2's copy reaches the DC, whose refusal still restarts the join.
def pendingBoot : State :=
  let s := { askedOne with budget := { askedOne.budget with crashReboot := 1 } }
  let s := (replay s [.order 0, .crash 1, .boot 1 [0, 2] false]).get!
  s
#guard ((pendingBoot.node 0).join.bind (·.syncFrom)) == some 2
#guard (settle pendingBoot 50).unjoined == [0, 1, 2]
-- The copy node 2 makes is older than what nodes 0 and 1 held when the DC asked: it violates
-- the highest CIB at a join, as in faults-303.
#guard copies askedOne == [([(0, v 0 3 1), (1, v 0 3 1), (2, v 0 3 0)], v 0 3 0)]
#guard !highestDuring askedOne
-- A copy the DC takes answers its request: the path of F-0010 leaves no request pending.
#guard ((joinedB.node 2).join.bind (·.syncFrom)) == none

/-! ## The properties -/

-- The initial cluster has settled and agrees.
#guard settledB b s₀ && agreementB b s₀

-- The path of F-0010, (b) above: node 0 is still primary, and one more round of its digests
-- would repair node 2 (its copy is newer), so the state does not count as settled.
#guard joinedB.settled && !settledB b joinedB && agreementB b joinedB
#guard (cibOf (pingRound b joinedB) 2) == cibOf joinedB 0
-- Agreement is checked of what the rounds of digests lead to: there node 2 is repaired.
#guard agreementApplies b joinedB && (repaired b joinedB).agree
#guard (repaired b joinedB).budget.pings == joinedB.budget.pings
-- Once node 0's controller demotes it, only node 2, behind, requests digests: its copies are
-- refused, the state is settled, and agreement fails.
def demotedB : State := (replay joinedB [.demote 0]).get!
#guard settledB b demotedB && agreementApplies b demotedB && !agreementB b demotedB
#guard (pingRound b demotedB).cibs == demotedB.cibs
-- The round leaves the budget of pings as it found it.
#guard (pingRound b demotedB).budget.pings == demotedB.budget.pings

-- A round of digests repairs one copy and another refuses it: node 0, the primary, at 0.3.0;
-- node 1 behind it at 0.2.0, node 2 ahead at 0.4.0. Node 1 takes node 0's copy, node 2 refuses
-- it, so the state is not settled, the repaired state is, and agreement fails there.
def threeWay : State :=
  let set (n : NodeId) (c : Cib) (s : State) := s.modifyNode n fun node => { node with cib := c }
  set 0 { version := v 0 3 0, content := [(k0, 3)] }
    (set 1 { version := v 0 2 0, content := [(k0, 2)] }
      (set 2 { version := v 0 4 0, content := [(k0, 4)] } s₀))
#guard threeWay.settled && !settledB b threeWay
#guard (cibOf (repaired b threeWay) 1) == cibOf threeWay 0
#guard (cibOf (repaired b threeWay) 2) == cibOf threeWay 2
#guard agreementApplies b threeWay && !agreementB b threeWay
-- From a settled state the rounds stop at once.
#guard repaired b demotedB == demotedB

-- The path of F-0010 satisfies the highest CIB at a join: node 0 copies 0.2.0, as new as any
-- CIB of the part when node 2 asked (agreement is what fails there).
def askedB : State := (replay (settle merged 20) [.elect 2, .offer 2 2, .offer 2 0, .offer 2 1,
  .finalize 2, .order 2]).get!
def snapB := (gen askedB (.deliver 0)).head!
#guard joinSync askedB snapB.1 snapB.2 == some ([(0, v 0 2 0), (1, v 0 2 0), (2, v 0 1 0)], v 0 2 0)
#guard joinHighestB askedB snapB.1 snapB.2

-- The DC copying its own CIB is not judged: the join of (a) copies node 0's in its finalize.
def beforeFinalA : State :=
  (replay (settle merged 20) [.elect 0, .offer 0 0, .offer 0 1, .offer 0 2]).get!
def finalA := (gen beforeFinalA (.finalize 0)).head!
#guard joinSync beforeFinalA finalA.1 finalA.2 == none
-- Nor is it when node 1 has applied an update the DC has not received yet (the DC takes its
-- copy outside corosync's order; the copies still converge).
def aheadOfDc : State := (replay beforeFinalA [.modify 1 k0 2, .order 1, .deliver 1]).get!
#guard (cibOf aheadOfDc 1).version == v 0 3 0 && (cibOf aheadOfDc 0).version == v 0 2 0
def finalAhead := (gen aheadOfDc (.finalize 0)).head!
#guard joinSync aheadOfDc finalAhead.1 finalAhead.2 == none
-- An update that a node parting from the node asked had applied does not count: node 1 applies
-- a change, node 2 (DC) asks node 0, and node 1 parts with its change dropped from the others.
def beforeSplit : State :=
  let s := (replay (settle merged 20) [.elect 2, .offer 2 2, .offer 2 0, .offer 2 1,
    .modify 1 k0 2, .order 1, .deliver 1, .finalize 2, .order 2]).get!
  { s with budget := { s.budget with partition := 1 } }
#guard (beforeSplit.node 0).inbox.length == 2
def split1 : State :=
  ((gen beforeSplit (.partition [0, 1, 2] [1])).find? fun (e, _) => e.dropped == [(0, 1), (2, 1)]).get!.2
#guard (split1.node 0).inbox.filterMap (fun | .msg _ (.syncToAll h held) _ => some (h, held) | _ => none) ==
  [(0, [(0, v 0 2 0), (2, v 0 1 0)])]
-- A request still in the DC's outbox at a split keeps the versions of the group of the node it
-- asks: node 2 (DC) asks node 0, node 0 parts from 1 and 2 missing node 1's change, and after
-- the merge the request reaches node 0 with node 1's version forgotten.
def outboxSplit : State :=
  let s := (replay (settle merged 20) [.elect 2, .offer 2 2, .offer 2 0, .offer 2 1,
    .modify 1 k0 2, .order 1, .deliver 1, .finalize 2]).get!
  let s := { s with budget := { s.budget with partition := 1 } }
  let s := ((gen s (.partition [0, 1, 2] [1, 2])).find? fun (e, _) => e.dropped == [(0, 1)]).get!.2
  (replay s [.merge [0] [1, 2], .order 2]).get!
#guard copies outboxSplit == [([(0, v 0 2 0)], v 0 2 0)]
#guard highestDuring outboxSplit
def snap1 := (gen split1 (.deliver 0)).head!
#guard joinSync split1 snap1.1 snap1.2 == some ([(0, v 0 2 0), (2, v 0 1 0)], v 0 2 0)
#guard joinHighestB split1 snap1.1 snap1.2
-- A finalize that starts the join again asks for nothing.
def finalLost := (gen lostBest (.finalize 2)).head!
#guard joinSync lostBest finalLost.1 finalLost.2 == none

-- The best offer's node restarts from an older CIB on disk before the DC finalizes, and the
-- join keeps its offer: the DC asks it for its CIB, now older than the offer of node 1.
-- Node 2, behind, is DC; nodes 0 and 1 offer 0.2.0, node 0's offer is best; node 0 crashes
-- before writing 0.2.0 to disk and starts again at 0.1.0.
def staleBest : State :=
  let s := (replay s₀ [.partition [0, 1, 2] [2]]).get!
  let s := settle ((replay (settle s 20) [.elect 2, .offer 2 2, .finalize 2, .modify 0 k0 1]).get!) 50
  let s := (replay s [.merge [0, 1] [2]]).get!
  (replay (settle s 20) [.elect 2, .offer 2 0, .offer 2 1, .crash 0, .boot 0 [1, 2] true,
    .offer 2 0, .offer 2 2]).get!
#guard (staleBest.node 2).join.map (·.best) == some (some (0, v 0 2 0))
#guard (cibOf staleBest 0).version == v 0 1 0
def finalStale := (gen staleBest (.finalize 2)).head!
-- The DC asks node 0; nothing is copied yet, and the DC records what its part held.
#guard joinSync staleBest finalStale.1 finalStale.2 == none
#guard ((finalStale.2.node 2).join.bind (·.syncFrom)) == some 0
#guard (finalStale.2.node 2).outbox.getLast?.map (·.2) ==
  some (.syncToAll 0 [(0, v 0 1 0), (1, v 0 2 0), (2, v 0 1 0)])
-- Node 0 copies 0.1.0 while node 1 held 0.2.0 when the DC asked.
#guard copies finalStale.2 == [([(0, v 0 1 0), (1, v 0 2 0), (2, v 0 1 0)], v 0 1 0)]
#guard !highestDuring finalStale.2
-- Node 1 refuses the older copy; the others take it, and the cluster settles apart.
def settledStale : State := settle (settle finalStale.2 50) 50
#guard (cibOf settledStale 1).version == v 0 2 0
#guard (cibOf settledStale 0).version == v 0 1 0
#guard settledB b settledStale && !agreementB b settledStale

/-! ## A small exploration -/

def tiny : Bounds := { nodes := 2, modifies := 1, pings := 1, partition := 1 }
def tinyRun := Explore.explore (system tiny) [] 8 200000
#guard tinyRun.complete
#guard tinyRun.states > 100

-- A node that restarted from an older CIB on disk wins the election (finding F-0013): node 0
-- changes the configuration and crashes once the change is ordered but before it applied it;
-- it starts again from 0.1.0 and becomes DC. Nodes 1 and 2 answer the join before they apply
-- the change, then apply it; the offers are equal, so the DC syncs its own 0.1.0, which nodes
-- 1 and 2 reject as older. The copies stay apart, and the DC's ping cannot repair them.
def restartedDc : State :=
  let s := (replay s₀ [.modify 0 k0 1, .order 0, .crash 0, .boot 0 [1, 2] true, .elect 0,
    .offer 0 0, .offer 0 1, .offer 0 2]).get!
  settle ((replay (settle s 50) [.finalize 0]).get!) 50
#guard (cibOf restartedDc 0) == initialCib
#guard (cibOf restartedDc 1) == { version := v 0 2 0, content := [(k0, 1)] }
#guard (cibOf restartedDc 2) == cibOf restartedDc 1
#guard restartedDc.settled && settledB b restartedDc && !agreementB b restartedDc

/-! ## A daemon's requests -/

-- A request the bounds list is made once, by any running node, and every node applies it.
def bd : Bounds := { nodes := 2, daemon := [some (.transaction [[(s0, some 1)]])] }
def d₀ : State := initial bd
#guard (kinds bd d₀).contains (.daemon 0 0) && (kinds bd d₀).contains (.daemon 1 0)
def d₁ : State := ((gen d₀ (.daemon 1 0)).head?.map (·.2)).get!
#guard !(kinds bd d₁).any (fun | .daemon .. => true | _ => false)
#guard d₁.budget.daemon == [none]
def settleD (s : State) : Nat → State
  | 0 => s
  | fuel + 1 =>
    match (kinds bd s).find? (fun | .deliver _ | .order _ => true | _ => false) with
    | some k => match (gen s k).head? with
      | some (_, t) => settleD t fuel
      | none => s
    | none => s
#guard ((settleD d₁ 10).node 0).cib.version == v 0 1 2 &&
  ((settleD d₁ 10).node 1).cib.version == v 0 1 2

/-! ## A DC that starts an election again -/

-- With a budget, a DC whose part has finished its join may start an election again: its part
-- is unjoined and runs a full join, under whichever node wins; without one, it may not.
def br : Bounds := { nodes := 2, reelections := 1 }
#guard (kinds br (initial br)).contains (.reelect 0)
#guard !(kinds {} (initial {})).any (fun | .reelect _ => true | _ => false)
def r₁ : State := ((gen (initial br) (.reelect 0)).head?.map (·.2)).get!
#guard r₁.unjoined == [0, 1] && (r₁.node 0).join.isNone && r₁.budget.reelections == 0
#guard (kinds br r₁).contains (.elect 1)
#guard !(kinds br r₁).any (fun | .reelect _ => true | _ => false)

/-! ## A DC that offers a join again -/

-- With a budget, a DC that runs a join may offer it again to another node of its part and to
-- itself, or to itself alone: after a finalized join, those are the members, to offer anew,
-- with the best offer kept; without a budget, it may not.
def bo : Bounds := { nodes := 3, reoffers := 1 }
#guard (kinds bo (initial bo)).contains (.reoffer 0 1) &&
  (kinds bo (initial bo)).contains (.reoffer 0 2)
#guard (kinds bo (initial bo)).contains (.reoffer 0 0)
#guard ((gen (initial bo) (.reoffer 0 0)).head?.bind fun (_, t) => (t.node 0).join.map
  (·.members)) == some [0]
#guard !(kinds {} (initial {})).any (fun | .reoffer .. => true | _ => false)
def o₁ : State := ((gen (initial bo) (.reoffer 0 2)).head?.map (·.2)).get!
#guard ((o₁.node 0).join.map fun j => (j.members, j.offered.isEmpty, j.finalized, j.best)) ==
  some ([0, 2], true, false, some (0, initialCib.version))
#guard o₁.budget.reoffers == 0 && !(kinds bo o₁).any (fun | .reoffer .. => true | _ => false)
#guard (kinds bo o₁).contains (.offer 0 0) && (kinds bo o₁).contains (.offer 0 2) &&
  !(kinds bo o₁).contains (.offer 0 1)
-- With a budget, the controller of a node that starts may start later than its CIB manager: the
-- join of the DC does not wait for the node, until the DC offers it to the node. Without a
-- budget, or in a part of its own, it may not.
def bn : Bounds := { bo with crashReboot := 1 }
def down₂ (b : Bounds) : State := (((gen (initial b) (.crash 2)).head?).map (·.2)).get!
#guard (kinds bn (down₂ bn)).contains (.boot 2 [0, 1] none) &&
  !(kinds bn (down₂ bn)).contains (.boot 2 [] none) &&
  !(kinds { bn with reoffers := 0 } (down₂ { bn with reoffers := 0 })).contains
    (.boot 2 [0, 1] none)
def up₂ : State := (((gen (down₂ bn) (.boot 2 [0, 1] none)).head?).map (·.2)).get!
#guard up₂.parts == [[0, 1, 2]] && up₂.unjoined.isEmpty && up₂.starting == [2] &&
  (up₂.node 0).join == ((down₂ bn).node 0).join
#guard (((gen up₂ (.reoffer 0 2)).head?).map fun (_, t) =>
  ((t.node 0).join.map (·.members), t.starting)) == some (some [0, 2], [])
-- Nor is it a member of the join of another node elected meanwhile. It is starting no more when
-- it becomes the DC itself, or crashes.
def lost₀ : State := (up₂.unjoin [0, 1, 2])
#guard [0, 1, 2].all fun n => (kinds bn lost₀).contains (.elect n)
#guard (((gen lost₀ (.elect 1)).head?).map fun (_, t) =>
  ((t.node 1).join.map (·.members), t.unjoined, t.starting)) == some (some [0, 1], [], [2])
#guard (((gen lost₀ (.elect 2)).head?).map fun (_, t) =>
  ((t.node 2).join.map (·.members), t.starting)) == some (some [0, 1, 2], [])
#guard ((gen lost₀ (.crash 2)).map fun (_, t) => t.starting) == [[]]
-- Before the join is finalized, it adds the two to the members and forgets only their offers.
def j₁ : Join := { members := [0, 1], offered := [(0, ⟨0, 1, 0⟩), (1, ⟨0, 1, 0⟩)] }
#guard (j₁.offerOne 0 2 true).members == [0, 1, 2] &&
  (j₁.offerOne 0 2 true).offered == [(1, ⟨0, 1, 0⟩)]
#guard (j₁.offerOne 0 2 false).offered == [(0, ⟨0, 1, 0⟩), (1, ⟨0, 1, 0⟩)]

/-! ## A copy of the DC's own CIB taken late (`Kind.syncLate`) -/

-- Without a budget (`Bounds.lateSyncs`), as in explorations, a DC that finalizes with its own
-- CIB takes the copy in that step; with one, it may also leave it to its CIB manager, and the
-- cluster has not settled until the copy is taken.
def ownJoin (b : Bounds) : State :=
  let j : Join :=
    { members := [0], offered := [(0, initialCib.version)], best := some (0, initialCib.version) }
  (initial b).modifyNode 0 fun n => { n with join := some j }
#guard (gen (ownJoin {}) (.finalize 0)).length == 1
#guard !(kinds {} (gen (ownJoin {}) (.finalize 0)).head!.2).contains (.syncLate 0)
-- Nor are the answers to offers steps of their own (`Bounds.answers`): the DC accepts an offer with
-- the version that the node's CIB has.
#guard !(kinds b (initial b)).any (· matches .answer ..)
#guard (initial b).offerVersion 0 1 == some initialCib.version &&
  (initial { b with answers := true }).offerVersion 0 1 == none
def bl : Bounds := { lateSyncs := 1 }
def lateJoin : State := ((gen (ownJoin bl) (.finalize 0))[1]?.map (·.2)).get!
#guard (lateJoin.node 0).outbox.isEmpty && lateJoin.budget.lateSyncs == 0
#guard !lateJoin.settled && (kinds bl lateJoin).contains (.syncLate 0)
def lateTaken : State := ((gen lateJoin (.syncLate 0)).head?.map (·.2)).get!
#guard (lateTaken.node 0).outbox == [(none, .replace initialCib)]
#guard (lateTaken.node 0).lateSyncs.isEmpty && !(kinds bl lateTaken).contains (.syncLate 0)

/-! ## Requests that need an element -/

-- A request that needs an element (`needs`) does nothing where the element is missing or has
-- another value: it fails if it is `strict`, and succeeds otherwise; where the element is, it is
-- applied as any other. Each node notes the version its CIB keeps or reaches.
def outcome (o : Out) : Node × List Note := (o.node, o.notes)
def held : Node := { cib := { version := v 0 1 4, content := [(s0, 1)] }, disk := initialCib }
#guard outcome (processRequest held 2 (.patch [(s0, none)] [(s0, 1)])) ==
  ({ held with cib := { version := v 0 1 5 }, pingModified := true }, [.applied 2 (v 0 1 5)])
#guard outcome (processRequest held 2 (.patch [(s0, none)] [(s0, 2)])) ==
  ({ held with pingModified := true }, [.applied 2 (v 0 1 4)])
#guard outcome (processRequest held 2 (.patch [(s1, some 3)] [(s1, 7)] true)) ==
  ({ held with pingModified := true }, [.failed 2 (v 0 1 4)])
#guard (processRequest held 2 (.patch [(s1, some 3)] [(s0, 1)] true)).notes == [.applied 2 (v 0 1 5)]

/-! ## A merge with a part that has no DC -/

-- When node 2, alone and without a DC, merges with the part of the DC 0, node 0 may carry on: it
-- offers a join to node 2 alone, or to itself again too, and keeps its best offer; or the part
-- elects a DC anew.
#guard split.carriesOn [0, 1] [2] == some (0, [2]) && split.carriesOn [2] [0, 1] == some (0, [2])
#guard (kinds b split).filter (· matches .merge ..) ==
  [.merge [0, 1] [2], .merge [0, 1] [2] (some true), .merge [0, 1] [2] (some false)]
def carried (reoffer : Bool) : State := (replay split [.merge [0, 1] [2] (some reoffer)]).get!
#guard (carried false).parts == [[0, 1, 2]] && (carried false).unjoined.isEmpty
#guard ((carried false).node 0).join ==
  some { members := [2], best := some (0, initialCib.version) }
#guard ((carried true).node 0).join ==
  some { members := [0, 2], best := some (0, initialCib.version) }
#guard (kinds b (carried false)).filter (· matches .elect _) == []
-- When both parts have a DC, or a node of the DC's part waits for an election, only the
-- election is possible.
#guard (kinds b apart).filter (· matches .merge ..) == [.merge [0, 1] [2]]
#guard { split with unjoined := [0, 1, 2] }.carriesOn [0, 1] [2] == none
-- A join that is not finished goes on, with the node that appeared as one more member.
def joining : State := split.modifyNode 0 fun n =>
  { n with join := some { members := [0, 1], offered := [(1, v 0 1 0)], best := some (1, v 0 1 0) } }
#guard ((replay joining [.merge [0, 1] [2] (some false)]).bind fun s => (s.node 0).join) ==
  some { members := [0, 1, 2], offered := [(1, v 0 1 0)], best := some (1, v 0 1 0) }
-- As when a node starts (`askedOne`), the best offer kept from the last full join can hide the
-- DC's CIB: the DC, at 0.3.0, asks the node that was away, whose 0.2.0 is better than the 0.1.0
-- kept from before. This takes no restart.
def away : State :=
  settle ((replay (settle ((replay s₀ [.modify 0 k0 1]).get!) 50)
    [.partition [0, 1, 2] [2], .modify 0 k0 2]).get!) 50
#guard (cibOf away 0).version == v 0 3 0 && (cibOf away 2).version == v 0 2 0
def askedAway : State :=
  (replay away [.merge [0, 1] [2] (some false), .offer 0 2, .finalize 0]).get!
#guard ((askedAway.node 0).join.bind (·.syncFrom)) == some 2 && !highestDuring askedAway
-- When the DC offers to itself again, its own offer wins.
#guard highestDuring ((replay away
  [.merge [0, 1] [2] (some true), .offer 0 2, .offer 0 0, .finalize 0]).get!)

/-! ## A transaction after a refused replacement (`Bounds.moves`) -/

-- After a node refused a replacement, a transaction that changes nothing may count
-- `num_updates` or `epoch`; one that changes the status section may count `epoch`; one that
-- changes the configuration counts it in any case.
#guard movedTransactions { version := v 0 1 4, content := [(s0, 1)] } [[(s0, some 1)]] ==
  [{ version := v 0 1 5, content := [(s0, 1)] }, { version := v 0 2 0, content := [(s0, 1)] }]
#guard movedTransactions { version := v 0 1 4 } [[(s0, some 1)]] ==
  [{ version := v 0 2 0, content := [(s0, 1)] }]
#guard movedTransactions { version := v 0 1 4 } [[(k0, some 1)]] == []
-- Only with a budget, only for the first transaction after the refusal, and not after a request
-- that changed the CIB in between.
def refusing (moves : Nat) (then_ : List Request) : State :=
  let s := initial { nodes := 1, moves }
  s.modifyNode 0 fun n => { n with
    cib := { version := v 0 3 0 },
    inbox := .msg 0 (.replace { version := v 0 2 0 }) false ::
      then_.map fun r => .msg 0 (.request r) false }
def versions (s : State) : List (List Version) :=
  let step (s : State) : List State := (gen s (.deliver 0)).map (·.2)
  let rec go : Nat → List State → List State
    | 0, ss => ss
    | n + 1, ss => go n (ss.flatMap step)
  (go (s.node 0).inbox.length [s]).map fun t => [(t.node 0).cib.version]
#guard versions (refusing 0 [.transaction [[]]]) == [[v 0 3 0]]
#guard versions (refusing 1 [.transaction [[]]]) == [[v 0 3 0], [v 0 3 1], [v 0 4 0]]
#guard versions (refusing 2 [.transaction [[]], .transaction [[]]]) ==
  [[v 0 3 0], [v 0 3 1], [v 0 4 0]]
#guard versions (refusing 1 [.patch [(s0, some 1)], .transaction [[]]]) == [[v 0 3 1]]
#guard versions (refusing 1 [.patch [(s0, none)], .transaction [[]]]) ==
  [[v 0 3 0], [v 0 3 1], [v 0 4 0]]
-- A copy that the node takes, even one like its own CIB, ends it.
#guard versions (let s := refusing 1 []
  s.modifyNode 0 fun n => { n with inbox := n.inbox ++
    [.msg 0 (.replace n.cib) false, .msg 0 (.request (.transaction [[]])) false] }) == [[v 0 3 0]]
-- A move counted in the configuration makes the CIB due for the disk, as any transaction.
#guard ((gen ((gen (refusing 1 [.transaction [[]]]) (.deliver 0)).head!.2) (.deliver 0)).all
  fun (_, t) => (t.node 0).dirty)

-- The request to sync that a DC makes for the CIB of another node may leave late as well: the DC
-- waits for the copy from the step that finalizes, and its CIB manager sends the request later,
-- after requests of other daemons.
def farJoin (b : Bounds) : State :=
  let j : Join := { members := [0, 1], best := some (1, initialCib.version),
                    offered := [(0, initialCib.version), (1, initialCib.version)] }
  (initial b).modifyNode 0 fun n => { n with join := some j }
#guard (gen (farJoin {}) (.finalize 0)).length == 1
def farLate : State := ((gen (farJoin bl) (.finalize 0))[1]?.map (·.2)).get!
#guard (farLate.node 0).lateSyncs == [1] && (farLate.node 0).outbox.isEmpty
#guard ((farLate.node 0).join.bind (·.syncFrom)) == some 1 && !farLate.settled
def farSent : State := ((gen farLate (.syncLate 0)).head?.map (·.2)).get!
#guard (farSent.node 0).lateSyncs.isEmpty
#guard (farSent.node 0).outbox.map (·.2) == [.syncToAll 1 (farLate.held 0)]

/-! ## The expected properties -/

/-- Whether every step `settle` takes from `s` satisfies `notRolledBackB`, and how many of them
take a copy it judges. -/
def keptDuring (s : State) : Bool × Nat :=
  let run := settleRun s 50
  (run.all fun (s, e, t) => notRolledBackB s e t,
   (run.filter fun (s, e, _) => (copyTaken s e).isSome).length)

-- A short run of the kind of F-0010, with two nodes: node 1 misses a change in a crash and
-- starts from disk; the DC, node 0, sends its CIB to all; before that copy is ordered, node 1
-- makes a change, which both apply. Node 0 then refuses its own copy as older, and node 1, whose
-- version counted up to that of the copy, takes it and loses the change that node 0 has.
def b2 : Bounds := { nodes := 2, modifies := 2, pings := 0, crashReboot := 1 }
def replay2 (s : State) (ks : List Kind) : Option State := ks.foldlM (fun s k =>
  if (kinds b2 s).contains k then (gen s k).head?.map (·.2) else none) s
def sentOld : List Kind := [.modify 0 k0 1, .order 0, .deliver 0, .crash 1, .boot 1 [0] false,
  .offer 0 1, .finalize 0, .modify 1 k0 2, .order 1, .order 0, .deliver 0, .deliver 0, .deliver 0,
  .deliver 1]
def beforeTaken : State := (replay2 (initial b2) sentOld).get!
#guard sentOld.length == 14
#guard (cibOf beforeTaken 0) == { version := v 0 3 0, content := [(k0, 2)] }
#guard (cibOf beforeTaken 1) == { version := v 0 2 0, content := [(k0, 2)] }
def takes := (gen beforeTaken (.deliver 1)).head!
#guard (copyTaken beforeTaken takes.1) ==
  some (1, 0, { version := v 0 2 0, content := [(k0, 1)] })
#guard (cibOf takes.2 1) == { version := v 0 2 0, content := [(k0, 1)] }
#guard !notRolledBackB beforeTaken takes.1 takes.2
-- Without the second change nothing is undone, and when node 0 has not applied it yet, the step
-- is not seen to undo what both have.
def unchanged : State := (replay2 (initial b2) [.modify 0 k0 1, .order 0, .deliver 0, .crash 1,
  .boot 1 [0] false, .offer 0 1, .finalize 0, .order 0]).get!
def takesFirst := (gen unchanged (.deliver 1)).head!
#guard (copyTaken unchanged takesFirst.1).isSome &&
  notRolledBackB unchanged takesFirst.1 takesFirst.2
def behind : State := beforeTaken.modifyNode 0 fun n =>
  { n with cib := { version := v 0 2 0, content := [(k0, 1)] } }
def takesBehind := (gen behind (.deliver 1)).head!
#guard (copyTaken behind takesBehind.1).isSome && notRolledBackB behind takesBehind.1 takesBehind.2
-- Not judged: a sender that parted, that is down, or whose CIB is older than its copy, as after
-- a start from disk (there the copy brings a change back).
#guard (copyTaken { beforeTaken with parts := [[0], [1]] } takes.1).isNone
#guard (copyTaken (beforeTaken.modifyNode 0 fun n => { n with status := .down }) takes.1).isNone
#guard (copyTaken (beforeTaken.modifyNode 0 fun n => { n with cib := initialCib }) takes.1).isNone
-- Nor is a node's own copy, or a copy that is refused.
#guard (copyTaken beforeTaken { action := .deliver 0 (.msg 0 (.replace (cibOf beforeTaken 0)) false) }).isNone
#guard (copyTaken (beforeTaken.modifyNode 1 fun n => { n with cib.version := v 0 2 1 })
  takes.1).isNone
-- An element that both removed and the copy brings back counts as undone too.
def removed : State :=
  let gone (n : Node) : Node := { n with cib.content := [] }
  (beforeTaken.modifyNode 0 gone).modifyNode 1 gone
def takesRemoved := (gen removed (.deliver 1)).head!
#guard !notRolledBackB removed takesRemoved.1 takesRemoved.2

-- The path of F-0010 with three nodes, (b) above, up to the copies: node 2 loses a change.
def beforeB : State :=
  let s := (replay (settle merged 20) [.elect 2, .offer 2 2, .offer 2 0, .offer 2 1,
    .finalize 2, .order 2]).get!
  let s := (replay s [.deliver 0, .deliver 1, .deliver 2]).get!
  (replay s [.modify 1 k0 2, .order 1, .order 0]).get!
#guard settle beforeB 50 == joinedB
#guard !(keptDuring beforeB).1
-- The join of (a) replaces the CIB of node 2, which was apart, and undoes nothing. Nor does the
-- merge below, where node 2 changed the configuration alone: that loss is by design.
#guard keptDuring (replay beforeFinalA [.finalize 0]).get! == (true, 2)
def losing : State :=
  let s := (replay (settle split 20) [.elect 2, .offer 2 2, .finalize 2, .modify 2 k0 1,
    .modify 0 k0 2]).get!
  let s := (replay (settle s 50) [.merge [0, 1] [2]]).get!
  (replay (settle s 20) [.elect 0, .offer 0 0, .offer 0 1, .offer 0 2, .finalize 0]).get!
#guard (cibOf losing 2) == { version := v 0 2 0, content := [(k0, 1)] }
#guard keptDuring losing == (true, 2)
#guard (cibOf (settle losing 50) 2) == { version := v 0 2 0, content := [(k0, 2)] }

-- Known violations that are none of what is meant (docstring of `expectNotRolledBack`). Values that
-- agree by chance: node 1, apart, sets the value 2 and loses it by design to the copy of node 0,
-- which has meanwhile processed a later request for the same value; node 1 has that still to come.
def bv : Bounds := { nodes := 2, modifies := 3, pings := 0, partition := 1, values := [1, 2] }
def replayV (s : State) (ks : List Kind) : State := ks.foldl (fun s k =>
  if (kinds bv s).contains k then ((gen s k).head!).2 else panic! "not enabled") s
def drain (n : NodeId) (s : State) : Nat → State
  | 0 => s
  | fuel + 1 => if (s.node n).inbox.isEmpty then s else drain n ((gen s (.deliver n)).head!.2) fuel
def chance : State :=
  let s := replayV (initial bv) [.partition [0, 1] [1], .modify 0 k0 1, .modify 1 k0 2, .order 0,
    .order 1]
  let s := replayV (drain 1 (drain 0 s 9) 9) [.merge [0] [1], .elect 0, .offer 0 0, .offer 0 1,
    .finalize 0, .order 0, .modify 0 k0 2, .order 0]
  replayV (drain 0 s 9) [.deliver 1]
def takesChance := (gen chance (.deliver 1)).head!
#guard (cibOf chance 0) == { version := v 0 3 0, content := [(k0, 2)] }
#guard (cibOf chance 1) == { version := v 0 2 0, content := [(k0, 2)] }
#guard !notRolledBackB chance takesChance.1 takesChance.2
#guard (cibOf (drain 1 chance 9) 1) == cibOf chance 0
-- A sender that started again from a CIB on its disk with the version of the copy: both nodes
-- discarded their status section, and the copy brings it back.
def discarded : State := beforeTaken.modifyNode 0 (fun n =>
    { n with cib := { version := v 0 2 0, content := [(k0, 1)] } }) |>.modifyNode 1 fun n =>
  { n with cib := { version := v 0 2 0, content := [(k0, 1)] },
           inbox := [.msg 0 (.replace { version := v 0 2 0, content := [(k0, 1), (s0, 1)] }) false] }
def takesDiscarded := (gen discarded (.deliver 1)).head!
#guard !notRolledBackB discarded takesDiscarded.1 takesDiscarded.2

-- The copies converge where the primary's digests repair them, and not where the primary is
-- behind its peers (F-0010 once node 0 is primary no more, F-0013).
#guard convergesB b s₀ && convergesB b joinedA && convergesB b joinedB
#guard !convergesB b demotedB && !convergesB b restartedDc && !convergesB b settledStale
-- A state where something is on its way is not judged.
#guard !beforeTaken.settled && convergesB b2 beforeTaken
-- Where no node is primary, no digests are compared and nothing repairs the copies.
def noPrimary : State :=
  let off (n : Node) : Node := { n with primary := false }
  (joinedB.modifyNode 0 off).modifyNode 2 off
#guard !convergesB b noPrimary

-- F-0010 to copies that stay apart, in 24 steps with two nodes: node 1, which missed the first
-- change, is the DC after the merge; the copy that node 0 makes for it lacks the second change.
def bApart : Bounds := { nodes := 2, modifies := 2, pings := 0, partition := 1 }
def apartRun : List Kind := [.partition [0, 1] [1], .modify 0 k0 1, .order 0, .deliver 0, .deliver 0,
  .deliver 1, .merge [0] [1], .deliver 0, .deliver 1, .elect 1, .demote 0, .offer 1 1, .offer 1 0,
  .finalize 1, .order 1, .deliver 0, .deliver 1, .modify 1 k0 2, .order 1, .order 0, .deliver 0,
  .deliver 0, .deliver 1, .deliver 1]
def apartEnd : State := apartRun.foldl (fun s k =>
  if (kinds bApart s).contains k then ((gen s k).head!).2 else panic! "not enabled") (initial bApart)
#guard apartRun.length == 24
#guard (cibOf apartEnd 0) == { version := v 0 3 0, content := [(k0, 2)] }
#guard (cibOf apartEnd 1) == { version := v 0 2 0, content := [(k0, 1)] }
#guard (apartEnd.node 1).dc && !agreementB bApart apartEnd && !convergesB bApart apartEnd
