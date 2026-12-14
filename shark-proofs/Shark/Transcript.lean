import Shark.Epoch

namespace Shark

/-- Randomized postprocessing of finite uniform experiments. Extend the
original tape bijection by the identity on the independent decoder coins. -/
theorem UniformEquivalent.postprocessCoins {f : A → V} {g : B → V}
    (h : UniformEquivalent f g) (decode : V → C → W) :
    UniformEquivalent (fun t : A × C => decode (f t.1) t.2)
                      (fun t : B × C => decode (g t.1) t.2) := by
  obtain ⟨e, same⟩ := h
  exact ⟨e.prod (Iso.refl C), fun t => congrArg (fun v => decode v t.2) (same t.1)⟩

namespace Transcript

/-! An ideal-output interface for one corrupt provider. Each ideal call makes
a fresh additive sharing or a fresh replicated sharing; one party's two
retained components of such a three-piece sharing are uniform independent
words. A selection gate freshly shares its result even when it selects an old
input. PRF keys here are opaque handles for ideal assignments. These hypotheses
describe the ideal calls, not the wire traffic of a concrete Gold, Beaver or
DPF implementation. This module does not prove that the Go program realizes
this interface. -/

structure SlotCoins (t b : Nat) where
  dbTag : BitVec t
  stashTag : BitVec t
  queryRSS : BitVec t × BitVec t
  flagTag : BitVec t
  flagBlock : BitVec b
  stashWord : BitVec b
  readOpening : BitVec t
  appendOpening : BitVec t
  rowRSS : BitVec b × BitVec b

structure InterfaceCoins (m t b : Nat) where
  dbKey : BitVec t
  dbKeyOther : BitVec t
  stashKey : BitVec t
  padKey : BitVec t
  dbDummy : Fin m → BitVec t
  stashDummy : Fin m → BitVec t
  slot : Fin m → SlotCoins t b

/-- Fields are ordered by local sender then peer, independently of which
data server is corrupt. -/
structure Opening (t : Nat) where
  sent : BitVec t
  received : BitVec t

def opening (tag own : BitVec t) : Opening t := ⟨own, tag - own⟩

theorem opening_correct (tag own : BitVec t) :
    (opening tag own).sent + (opening tag own).received = tag := by
  simp only [opening]; grind only

structure DataSetup (m t : Nat) where
  dbKey : BitVec t
  stashKey : BitVec t
  padKey : BitVec t
  dbDummy : Fin m → BitVec t
  stashDummy : Fin m → BitVec t

structure DealerSetup (n m t b : Nat) where
  dbKeyShares : BitVec t × BitVec t
  dbDummyShares : Fin m → Opening t
  otherTable : Addr n m → BitVec b

inductive Setup (n m t b : Nat) where
  | data (s : DataSetup m t)
  | dealer (s : DealerSetup n m t b)

structure DataCall (t b : Nat) where
  localDbTag : BitVec t
  localStashTag : BitVec t
  localDbDummy : BitVec t
  localStashDummy : BitVec t
  localLookupFlagTag : BitVec t
  localLookupFlagBlock : BitVec b
  localLookupWord : BitVec b
  dbOpening : Option (Opening t)
  appendOpening : Opening t
  fetchedTableShare : Option (BitVec b)

structure StashRow (n m b : Nat) where
  label : Addr n m
  held : BitVec b × BitVec b

structure Slot (n m t b : Nat) where
  queryConversion : BitVec t × BitVec t
  dataCall : Option (DataCall t b)
  appended : StashRow n m b

structure View (n m k t b : Nat) where
  base : EpochView n m k b
  setup : Setup n m t b
  slot : Fin m → Slot n m t b

/-- A data server reads the two dummy shares retained during setup. Its own
opened-tag share determines the peer's message. Its physical read indexes
the same local table as setup. The dealer receives only the public append
label and its own replicated-share components at this interface. -/
def decode (db : Fin n → BitVec b) (dbCode stashCode : Addr n m → BitVec t)
    (v : EpochView n m k b) (coins : InterfaceCoins m t b) : View n m k t b where
  base := v
  setup := match v.setup.dealerLayout with
    | some p => .dealer {
        dbKeyShares := (coins.dbKey, coins.dbKeyOther)
        dbDummyShares := fun i => opening (dbCode (p.toFun (.inr i))) (coins.dbDummy i)
        otherTable := fun a => shuffledBlock p db a - v.setup.tableShares a }
    | none => .data ⟨coins.dbKey, coins.stashKey, coins.padKey, coins.dbDummy, coins.stashDummy⟩
  slot i :=
    let c := coins.slot i
    let r := v.requests i
    { queryConversion := c.queryRSS
      dataCall := match r.messages.server with
        | .shuffler => none
        | .first .. | .second .. => some {
            localDbTag := c.dbTag
            localStashTag := c.stashTag
            localDbDummy := coins.dbDummy i
            localStashDummy := coins.stashDummy i
            localLookupFlagTag := c.flagTag
            localLookupFlagBlock := c.flagBlock
            localLookupWord := c.stashWord
            dbOpening := r.databaseRead.map fun a => opening (dbCode a) c.readOpening
            appendOpening := opening (stashCode r.stashAppend) c.appendOpening
            fetchedTableShare := r.databaseRead.map v.setup.tableShares }
      appended := ⟨r.stashAppend, c.rowRSS⟩ }

/-- Stash rows remain the same when supplied to a later lookup. The dependent
index permits only rows appended strictly before the current slot. -/
def View.stashBefore (v : View n m k t b) (i : Fin m) (j : Fin i.val) : StashRow n m b :=
  (v.slot ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).appended

theorem copied_row (v : View n m k t b) (i j : Fin m) (prior : j < i) :
    v.stashBefore i ⟨j.val, prior⟩ = (v.slot j).appended := rfl

/-- Client query coins and both client-side replies are precisely those of the
joint base experiment, which retains the corrupt data server's matching copy. -/
theorem same_messages (db : Fin n → BitVec b) (dbCode stashCode : Addr n m → BitVec t)
    (v : EpochView n m k b) (c : InterfaceCoins m t b) (i : Fin m) :
    ((decode db dbCode stashCode v c).base.requests i).messages = (v.requests i).messages := rfl

/-- The ideal interface transcript has a simulator using only the corrupt
clients' indices. The two encoding functions supply the public labels of
database and stash tag-pool positions. A reduction from physical transcripts to these fresh
ideal outputs is a separate theorem. -/
theorem idealTranscript_private (encode : Fin n → BitVec k) (db : Fin n → BitVec b)
    (dbCode stashCode : Addr n m → BitVec t) (role : ShareRole) (before : Provisional n m k b) :
    ∃ sim : Leakage n m → EpochTape n m k b × InterfaceCoins m t b → View n m k t b,
      ∀ corrupt q, UniformEquivalent
        (fun u : EpochTape n m k b × InterfaceCoins m t b =>
          decode db dbCode stashCode (realEpoch encode db role before corrupt q u.1) u.2)
        (sim (disclose corrupt q)) := by
  obtain ⟨sim, privateEpoch⟩ := blockStore_private encode db role before
  exact ⟨fun leak u => decode db dbCode stashCode (sim leak u.1) u.2,
         fun corrupt q => (privateEpoch corrupt q).postprocessCoins (decode db dbCode stashCode)⟩

end Transcript
end Shark
