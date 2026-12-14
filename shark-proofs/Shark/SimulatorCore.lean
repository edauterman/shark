import Shark.Observed

/-! The simulator's core as a circuit in its label table and tape, for each
    role, with the disclosed indices fixed. Its inputs arrive as records on
    wires, so the basis must let a circuit read their fields (`TapeReads`).
    These are the long derivations; `SimulatorCost` builds on them. -/
namespace Shark.EndToEnd
open Circuits Games
open SecurityTheorem (Role)

/-- Every field of the simulator's random inputs can be read from a wire. -/
def TapeReads (base : Basis) (v : Nat → Nat) (x : Parameters) : Prop :=
  (reads_of% base v (AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)) ∧
  (reads_of% base v (AppendixB.DataSetup x.n x.m x.p x.w)) ∧
  (reads_of% base v (AppendixB.DataSlotCoins x.p x.k x.w)) ∧
  (reads_of% base v (AppendixB.RssTape (StashDPF.Tag x.p))) ∧
  (reads_of% base v (AppendixB.RssTape (StashDPF.Word x.w))) ∧
  (reads_of% base v (StashDPF.Front x.tagDPF x.wordDPF)) ∧
  (reads_of% base v (ArithmeticWire.Noise (StashDPF.Tag x.p))) ∧
  (reads_of% base v (ArithmeticWire.Noise (StashDPF.Word x.w))) ∧
  (reads_of% base v (Layout x.n x.m)) ∧
  (reads_of% base v (AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)) ∧
  (reads_of% base v (AppendixB.DealerSlotCoins x.p x.k x.w)) ∧
  (reads_of% base v (ArithmeticWire.Triple (StashDPF.Tag x.p))) ∧
  (reads_of% base v (ArithmeticWire.Triple (StashDPF.Word x.w))) ∧
  (reads_of% base v (VectorDealer.SlotCoins x.w))

/-- Records the simulator rebuilds from fields of its tape, at the unit cost. -/
class SimWiring (base : Basis) (v : Nat → Nat) : Prop where
  rssTape : ∀ {R : Type} [Shape R], base.Has (fun x : R × R × R => AppendixB.RssTape.mk x.1 x.2.1 x.2.2) (v 0)

macro_rules
  | `(tactic| comp_at Shark.AppendixB.RssTape.mk) => `(tactic| apply PComp.gate3 SimWiring.rssTape)

/-- Evaluating the database label function at one address, with its key on a
    wire. The shuffler's simulator is given the real key, as the shuffler is. -/
class PrfOps (base : Basis) (v : Nat → Nat) (x : Parameters) : Prop where
  db : ∀ a : Addr x.n x.m, base.Has (fun k : x.D => x.db k a) (v 0)

theorem PComp.prfTable {base : Basis} {v : Nat → Nat} {x : Parameters} [PrfOps base v x]
    [Wiring base v] [DimN v x.n] [DimM v x.m] {Y : Type} [Shape Y] {R : Poly} {k : Y → x.D}
    (hk : PComp base v R k) :
    PComp base v ((((Poly.var 2).mul (R.add (.var 0))).add ((Poly.var 1).mul (R.add (.var 0)))).add
      (.var 0)) (fun y => x.db (k y)) :=
  PComp.piAddr (fun i => PComp.gate (PrfOps.db (.inl i)) hk)
    (fun j => PComp.gate (PrfOps.db (.inr j)) hk)

macro_rules
  | `(tactic| comp_at Shark.SecurityTheorem.Parameters.db) => `(tactic| apply PComp.prfTable)

/-- A block table over all addresses: the block at a real address and zero at
    a dummy one. -/
def blockAt {n m b : Nat} (db : Fin n → BitVec b) : Addr n m → BitVec b
  | .inl x => db x
  | .inr _ => 0

theorem shuffledBlock_eq {n m b : Nat} (shuffle : Iso (Addr n m) (Addr n m))
    (db : Fin n → BitVec b) (pos : Addr n m) :
    shuffledBlock shuffle db pos = blockAt db (shuffle.invFun pos) := by
  unfold shuffledBlock blockAt
  cases shuffle.invFun pos <;> rfl

comp_opaque Shark.shuffledBlock Shark.EndToEnd.blockAt

macro_rules
  | `(tactic| comp_at Shark.shuffledBlock) => `(tactic| simp -zeta only [shuffledBlock_eq])

/-- The gates the simulator needs beyond those of the reductions: reads of
    its tape, arithmetic on index shares, the database label function, and a
    few record constructors. -/
structure SimGates (base : Basis) (v : Nat → Nat) (x : Parameters) : Prop where
  reads : TapeReads base v x
  index : WordOps base v x.k
  prf : PrfOps base v x
  wiring : SimWiring base v

/-- Make the field reads of `h` available to the circuit rules. -/
macro "use_reads " h:ident : tactic =>
  `(tactic| (unfold TapeReads at $h:ident; repeat (cases ‹_ ∧ _›)))

-- Shared local definitions accumulate in nested input products. Each
-- component carries its own shape in these three derivations.
set_option synthInstance.maxSize 2048

set_option maxHeartbeats 16000000 in
theorem simulator_data_first : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (leak : Leakage x.n x.m),
    PComp base v R (fun kt : Table x (.data .first) × Norm x (.data .first) =>
      simCore x (.data .first) leak kt.1 kt.2) := by
  apply Exists.intro
  intro x base v g sg leak
  use_gates g
  have rd := sg.reads
  haveI := sg.index
  haveI := sg.prf
  haveI := sg.wiring
  use_reads rd
  haveI : Nonempty x.G := ⟨x.alphabet.tapes.get ⟨0, x.alphabet.positive⟩⟩
  comp

set_option maxHeartbeats 16000000 in
theorem simulator_data_second : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (leak : Leakage x.n x.m),
    PComp base v R (fun kt : Table x (.data .second) × Norm x (.data .second) =>
      simCore x (.data .second) leak kt.1 kt.2) := by
  apply Exists.intro
  intro x base v g sg leak
  use_gates g
  have rd := sg.reads
  haveI := sg.index
  haveI := sg.prf
  haveI := sg.wiring
  use_reads rd
  haveI : Nonempty x.G := ⟨x.alphabet.tapes.get ⟨0, x.alphabet.positive⟩⟩
  comp

set_option maxHeartbeats 16000000 in
theorem simulator_dealer : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (leak : Leakage x.n x.m),
    PComp base v R (fun kt : Table x .dealer × Norm x .dealer =>
      simCore x .dealer leak kt.1 kt.2) := by
  apply Exists.intro
  intro x base v g sg leak
  use_gates g
  have rd := sg.reads
  haveI := sg.index
  haveI := sg.prf
  haveI := sg.wiring
  use_reads rd
  haveI : Nonempty x.G := ⟨x.alphabet.tapes.get ⟨0, x.alphabet.positive⟩⟩
  comp

end Shark.EndToEnd
