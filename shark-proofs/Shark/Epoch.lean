import Shark.Read
import Shark.Shares

/-! One refresh interval in the collision-free, ideal-private-computation hybrid.
The types distinguish an observable physical database position from the logical
index that produced it. Conditioning on the two ordered pools of distinct tag
values lets us use positions in those pools as lossless names for tags. -/

namespace Shark

abbrev Trace (n m : Nat) := Fin m → Fin n
abbrev Leakage (n m : Nat) := Fin m → Option (Fin n)
abbrev Layout (n m : Nat) := Iso (Addr n m) (Addr n m)

/-- Independent uniform DB and stash assignments, followed by the first data
server's table of additive shares in *physical* order. -/
abbrev SetupTape (n m b : Nat) :=
  (Layout n m × Layout n m) × (Addr n m → BitVec b)
abbrev EpochTape (n m k b : Nat) := SetupTape n m b × (Fin m → ShareTape k b)

structure EpochSetupView (n m b : Nat) where
  dealerLayout : Option (Layout n m)
  tableShares : Addr n m → BitVec b

structure RequestView (n m k b : Nat) where
  databaseRead : Option (Addr n m)
  stashAppend : Addr n m
  messages : ShareView k b

structure EpochView (n m k b : Nat) where
  setup : EpochSetupView n m b
  requests : Fin m → RequestView n m k b

def disclose (corrupt : Fin m → Bool) (q : Trace n m) : Leakage n m :=
  fun i => if corrupt i then some (q i) else none

/-- The first reply share before masking may depend on the dealer's private
preprocessing, either layout, the entire access history and the query coins.
The dealer's fixed auxiliary information can be closed over by this function. -/
abbrev Provisional (n m k b : Nat) :=
  Trace n m → SetupTape n m b → Fin m → BitVec k → BitVec b → BitVec b

private def visibleLayout (role : ShareRole) (p : Layout n m) : Option (Layout n m) :=
  match role with
  | .shuffler => some p
  | _ => none

private def visibleRead (role : ShareRole) (a : Addr n m) : Option (Addr n m) :=
  match role with
  | .shuffler => none
  | _ => some a

private def tableView (role : ShareRole) (db : Fin n → BitVec b) (s : SetupTape n m b) :=
  match role with
  | .second => fun a => shuffledBlock s.1.1 db a - s.2 a
  | _ => s.2

/-- The shuffler's setup view determines both shuffled block shares from the
public database. A data server sees its own entire shuffled share table.
The shuffler sees the opened stash label but never the physical read. -/
def realEpoch (encode : Fin n → BitVec k) (db : Fin n → BitVec b)
    (role : ShareRole) (before : Provisional n m k b) (corrupt : Fin m → Bool)
    (q : Trace n m) (t : EpochTape n m k b) : EpochView n m k b :=
  let s := t.1
  let perm := s.1.1
  let tags := s.1.2
  { setup := ⟨visibleLayout role perm, tableView role db s⟩
    requests := fun i =>
      let a := readAddress tags q i
      let block := readResult tags perm db q i
      ⟨visibleRead role (perm.toFun a), tags.toFun a,
       shareReal role (corrupt i) (encode (q i)) block (before q s i) (t.2 i)⟩ }

/-- No honest client's index and no stash-hit bit are inputs. The simulator
uses successive public slot numbers for both tag streams. -/
def simulateEpoch (encode : Fin n → BitVec k) (db : Fin n → BitVec b)
    (role : ShareRole) (leak : Leakage n m) (t : EpochTape n m k b) : EpochView n m k b :=
  let s := t.1
  { setup := ⟨visibleLayout role s.1.1, s.2⟩
    requests := fun i =>
      ⟨visibleRead role (s.1.1.toFun (.inr i)), s.1.2.toFun (.inr i),
       shareSimFromIndex encode db role (leak i) (t.2 i)⟩ }

/-- A triangular change of random tape. The bijection on later coins can
depend on the original earlier coins, which its inverse first recovers. -/
private def fiber (e : Iso α α) (f : α → Iso β β) : Iso (α × β) (α × β) where
  toFun x := (e.toFun x.1, (f x.1).toFun x.2)
  invFun y := (e.invFun y.1, (f (e.invFun y.1)).invFun y.2)
  left_inv x := by simp [e.left_inv, Iso.left_inv]
  right_inv y := by simp [e.right_inv, Iso.right_inv]

private def dbMapChange (role : ShareRole) (q : Trace n m) : Iso (Layout n m) (Layout n m) :=
  match role with
  | .shuffler => Iso.refl _
  | _ => Iso.precompPerm (slotPerm q)

private def complement (x : BitVec b) : Iso (BitVec b) (BitVec b) :=
  let twice : ∀ y : BitVec b, x - (x - y) = y := by
    intro y
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  ⟨fun y => x - y, fun y => x - y, twice, twice⟩

private def tableChange (role : ShareRole) (db : Fin n → BitVec b) (p : Layout n m) :
    Iso (Addr n m → BitVec b) (Addr n m → BitVec b) :=
  match role with
  | .second => Iso.pi fun a => complement (shuffledBlock p db a)
  | _ => Iso.refl _

private def setupChange (role : ShareRole) (db : Fin n → BitVec b) (q : Trace n m) :
    Iso (SetupTape n m b) (SetupTape n m b) :=
  fiber ((dbMapChange role q).prod (Iso.precompPerm (slotPerm q)))
    (fun maps => tableChange role db maps.1)

def epochCoupling (encode : Fin n → BitVec k) (db : Fin n → BitVec b)
    (role : ShareRole) (before : Provisional n m k b) (corrupt : Fin m → Bool)
    (q : Trace n m) : Iso (EpochTape n m k b) (EpochTape n m k b) :=
  fiber (setupChange role db q) fun s =>
    Iso.pi fun i => shareCoupling role (corrupt i) (encode (q i)) (db (q i)) (before q s i)

theorem epoch_agrees (encode : Fin n → BitVec k) (db : Fin n → BitVec b)
    (role : ShareRole) (before : Provisional n m k b) (corrupt : Fin m → Bool)
    (q : Trace n m) (t : EpochTape n m k b) :
    simulateEpoch encode db role (disclose corrupt q)
      ((epochCoupling encode db role before corrupt q).toFun t) =
    realEpoch encode db role before corrupt q t := by
  simp only [simulateEpoch, realEpoch, readAddress_eq_accessed, readResult_eq, EpochView.mk.injEq]
  constructor
  · cases role <;> rfl
  · funext i
    rw [RequestView.mk.injEq]
    exact ⟨by cases role <;> rfl, rfl,
      (shareReal_eq_simFromIndex encode db role (corrupt i) (q i) (before q t.1 i) _).symm⟩

/-- A single simulator for every fixed history and every coalition of clients.
Its only private input is the indices at corrupt slots. -/
def EpochPrivate (real : (Fin m → Bool) → Trace n m → EpochTape n m k b → EpochView n m k b) :=
  ∃ sim : Leakage n m → EpochTape n m k b → EpochView n m k b,
    ∀ corrupt q, UniformEquivalent (real corrupt q) (sim (disclose corrupt q))

theorem blockStore_private (encode : Fin n → BitVec k) (db : Fin n → BitVec b)
    (role : ShareRole) (before : Provisional n m k b) :
    EpochPrivate (realEpoch encode db role before) :=
  ⟨simulateEpoch encode db role, fun corrupt q =>
    ⟨epochCoupling encode db role before corrupt q, epoch_agrees encode db role before corrupt q⟩⟩

/-- Composition over any finite number of independent refresh intervals with
one fixed corrupt provider. Corrupt slots and request sequences may vary. -/
theorem refreshes_private {epochs : Nat} (encode : Fin n → BitVec k) (db : Fin n → BitVec b)
    (role : ShareRole) (before : Fin epochs → Provisional n m k b)
    (corrupt : Fin epochs → Fin m → Bool) (q : Fin epochs → Trace n m) :
    UniformEquivalent
      (fun (ts : Fin epochs → EpochTape n m k b) e =>
        realEpoch encode db role (before e) (corrupt e) (q e) (ts e))
      (fun (ts : Fin epochs → EpochTape n m k b) e =>
        simulateEpoch encode db role (disclose (corrupt e) (q e)) (ts e)) := by
  refine ⟨Iso.pi (fun e => epochCoupling encode db role (before e) (corrupt e) (q e)), ?_⟩
  intro ts
  exact funext fun e => epoch_agrees encode db role (before e) (corrupt e) (q e) (ts e)

end Shark
