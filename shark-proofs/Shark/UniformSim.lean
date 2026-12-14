import Shark.SimulatorCore

/-! The simulator as one circuit for all disclosures.

    `SimulatorCore` fixes the disclosed indices and the corrupt party's two
    seeds before choosing a circuit. Here both arrive on wires, so one circuit
    serves every request history. This needs a few more elementary gates,
    each at the unit cost: three operations on optional values, comparison of
    a block index with a constant, a multiplexer on index shares, the seed
    expansion, and reads of the records involved. -/
namespace Shark.Circuits
open StashDPF (Tag Word)

/-- Optional values of one type on wires: the presence bit, the payload with
    a default when absent, and the option rebuilt from a bit and a payload.
    The last two select between values by a computed bit, so each is charged
    the unit cost, and each is asked for only at the types the simulator uses. -/
class OptionOps (base : Basis) (v : Nat → Nat) (A : Type) [Shape A] : Prop where
  isSome : base.Has (fun o : Option A => o.isSome) (v 0)
  getD : ∀ d : A, base.Has (fun o : Option A => o.getD d) (v 0)
  guard : base.Has (fun p : Bool × A => bif p.1 then some p.2 else none) (v 0)

/-- Comparing a block index on a wire with a fixed index. -/
class IndexOps (base : Basis) (v : Nat → Nat) (n : Nat) : Prop where
  eq : ∀ c : Fin n, base.Has (fun a : Fin n => decide (a = c)) (v 0)

instance {v : Nat → Nat} {n : Nat} [DimN v n] : LenLe v (List.finRange n) (.var 2) :=
  ⟨by simp only [List.length_finRange, Poly.eval]; exact DimN.le⟩

namespace PComp
variable {base : Basis} {v : Nat → Nat} {Y A B : Type} [Shape Y] [Shape A] [Shape B] {R Q : Poly}

/-- Mapping a circuit over an optional value held on a wire, at three units
    beyond the mapped circuit. -/
theorem optionMap [OptionOps base v A] [OptionOps base v B] {o : Y → Option A} {f : Y → A → B}
    (ho : PComp base v R o) (hf : PComp base v Q (fun z : Y × A => f z.1 z.2)) :
    PComp base v ((R.add Q).add ((Poly.var 0).add ((Poly.var 0).add (.var 0))))
      (fun y => (o y).map (f y)) := by
  by_cases ne : Nonempty A
  · let d : A := Classical.choice ne
    have e : (fun y => (o y).map (f y)) = fun y =>
        (fun z : Y × Option A => bif z.2.isSome then some (f z.1 (z.2.getD d)) else none)
          (y, o y) := by
      funext y
      cases o y <;> rfl
    rw [e]
    have body := gate2 (v := v) (g := fun (b : Bool) (a : B) => bif b then some a else none)
      (OptionOps.guard (A := B))
      (gate (OptionOps.isSome (A := A)) (snd (ident (base := base) (v := v) (A := Y × Option A))))
      (then_ (pair (fst ident) (gate (OptionOps.getD d) (snd ident))) hf)
    exact (then_ (pair ident ho) body).le (by simp only [Poly.eval]; omega)
  · have e : (fun y => (o y).map (f y)) = fun _ => none := by
      funext y
      cases h : o y with
      | none => rfl
      | some a => exact absurd ⟨a⟩ ne
    rw [e]
    exact (const none).le (Nat.zero_le _)

theorem optionGetD [OptionOps base v A] {o : Y → Option A} {d : A} (ho : PComp base v R o) :
    PComp base v (R.add (.var 0)) (fun y => (o y).getD d) :=
  gate (OptionOps.getD d) ho

/-- Reading a fixed table at a block index held on a wire: compare the index
    with each position and keep the matching entry. -/
theorem lookup [IndexOps base v n] [MuxOps base v B] [DimN v n] [Inhabited B] {f : Fin n → B}
    {a : Y → Fin n} (ha : PComp base v R a) :
    PComp base v (R.add ((Poly.var 2).mul ((Poly.var 0).add (.var 0)))) (fun y => f (a y)) := by
  have key : ∀ (c : Fin n) (L : List (Fin n)), c ∈ L →
      L.foldr (fun b r => bif decide (c = b) then f b else r) default = f c := by
    intro c L
    induction L with
    | nil => intro h; exact absurd h List.not_mem_nil
    | cons b bs ih =>
      intro h
      rw [List.foldr_cons]
      by_cases e : c = b
      · subst e; simp
      · rcases List.mem_cons.mp h with h' | h'
        · exact absurd h' e
        · rw [ih h']; simp [e]
  have e : (fun y => f (a y)) = fun y => (fun z : Fin n =>
      (List.finRange n).foldr (fun b r => bif decide (z = b) then f b else r) default) (a y) := by
    funext y
    exact (key (a y) _ (List.mem_finRange _)).symm
  rw [e]
  have loop := foldr (base := base) (v := v) (L := List.finRange n)
    (init := fun _ : Fin n => (default : B))
    (step := fun z b r => bif decide (z = b) then f b else r) (const _)
    (fun b => gate3 MuxOps.mux (gate (IndexOps.eq b) (fst ident)) (const (f b)) (snd ident))
  exact (then_ ha loop).le (by simp only [Poly.eval, Nat.zero_add, Nat.add_zero]; omega)

end PComp
end Shark.Circuits

namespace Shark.EndToEnd
open Circuits
open SecurityTheorem (Role)

/-- The seed expansion at one edge, slot and word, with the seed on a wire. -/
class ExpandOps (base : Basis) (v : Nat → Nat) (x : Parameters) : Prop where
  scalar : ∀ e i, base.Has (fun sd : x.Seed => x.expand.scalar e sd i) (v 0)
  extra : ∀ e j i, base.Has (fun sd : x.Seed => x.expand.extra e sd j i) (v 0)

theorem PComp.expandScalar {base : Basis} {v : Nat → Nat} {x : Parameters} [ExpandOps base v x]
    {Y : Type} [Shape Y] {R : Poly} {e : Channels.Edge} {i : Fin x.m} {sd : Y → x.Seed}
    (h : PComp base v R sd) :
    PComp base v (R.add (.var 0)) (fun y => x.expand.scalar e (sd y) i) :=
  PComp.gate (ExpandOps.scalar e i) h

theorem PComp.expandExtra {base : Basis} {v : Nat → Nat} {x : Parameters} [ExpandOps base v x]
    {Y : Type} [Shape Y] {R : Poly} {e : Channels.Edge} {j : Fin x.d} {i : Fin x.m} {sd : Y → x.Seed}
    (h : PComp base v R sd) :
    PComp base v (R.add (.var 0)) (fun y => x.expand.extra e (sd y) j i) :=
  PComp.gate (ExpandOps.extra e j i) h

macro_rules | `(tactic| comp_at Option.map) => `(tactic| apply PComp.optionMap)
macro_rules | `(tactic| comp_at Option.getD) => `(tactic| apply PComp.optionGetD)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.Public.encode) => `(tactic| apply PComp.lookup)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.Public.database) => `(tactic| apply PComp.lookup)
macro_rules
  | `(tactic| comp_at Shark.EndToEnd.Parameters.words) => `(tactic| apply PComp.lookup)
macro_rules
  | `(tactic| comp_at Shark.PackedSeeds.Expand.scalar) => `(tactic| apply PComp.expandScalar)
macro_rules
  | `(tactic| comp_at Shark.PackedSeeds.Expand.extra) => `(tactic| apply PComp.expandExtra)

instance {q b : Nat} : Inhabited (ShareClientView q b) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Reads of the records that appear once the seeds and the disclosure are
    on wires. -/
def UniformReads (base : Basis) (v : Nat → Nat) (x : Parameters) : Prop :=
  (reads_of% base v (Channels.Draw x.p x.w)) ∧
  (reads_of% base v (ShareClientView x.k x.w))

/-- The gates a simulator circuit needs, beyond `Gates` and `SimGates`, to
    take the disclosed indices and the corrupt party's seeds as inputs. -/
structure UniformGates (base : Basis) (v : Nat → Nat) (x : Parameters) : Prop where
  optIndex : OptionOps base v (Fin x.n)
  optClient : OptionOps base v (BitVec x.k × BitVec x.k × StashDPF.Word x.w)
  optView : OptionOps base v (ShareClientView x.k x.w)
  optShare : OptionOps base v (BitVec x.k)
  index : IndexOps base v x.n
  indexMux : MuxOps base v (BitVec x.k)
  expand : ExpandOps base v x
  reads : UniformReads base v x

-- Shared local definitions accumulate in nested input products. Each
-- component carries its own shape in these three derivations.
set_option synthInstance.maxSize 2048

set_option maxHeartbeats 64000000 in
theorem uniform_data_first : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (_ : UniformGates base v x),
    PComp base v R (fun inp : Leakage x.n x.m × (x.Seed × x.Seed) ×
        Table x (.data .first) × Norm x (.data .first) =>
      PackedConcrete.dataSimulator x.tagDPF x.wordDPF x.store x.words x.expand
        ⟨inp.2.1.1, inp.2.1.2⟩ .first inp.1 inp.2.2.1 inp.2.2.2) := by
  apply Exists.intro
  intro x base v g sg ug
  use_gates g
  have rd := sg.reads
  haveI := sg.index
  haveI := sg.prf
  haveI := sg.wiring
  use_reads rd
  haveI := ug.optIndex
  haveI := ug.optClient
  haveI := ug.optView
  haveI := ug.optShare
  haveI := ug.index
  haveI := ug.indexMux
  haveI := ug.expand
  have ur := ug.reads
  unfold UniformReads at ur
  repeat (cases ‹_ ∧ _›)
  haveI : Nonempty x.G := ⟨x.alphabet.tapes.get ⟨0, x.alphabet.positive⟩⟩
  comp

set_option maxHeartbeats 64000000 in
theorem uniform_data_second : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (_ : UniformGates base v x),
    PComp base v R (fun inp : Leakage x.n x.m × (x.Seed × x.Seed) ×
        Table x (.data .second) × Norm x (.data .second) =>
      PackedConcrete.dataSimulator x.tagDPF x.wordDPF x.store x.words x.expand
        ⟨inp.2.1.1, inp.2.1.2⟩ .second inp.1 inp.2.2.1 inp.2.2.2) := by
  apply Exists.intro
  intro x base v g sg ug
  use_gates g
  have rd := sg.reads
  haveI := sg.index
  haveI := sg.prf
  haveI := sg.wiring
  use_reads rd
  haveI := ug.optIndex
  haveI := ug.optClient
  haveI := ug.optView
  haveI := ug.optShare
  haveI := ug.index
  haveI := ug.indexMux
  haveI := ug.expand
  have ur := ug.reads
  unfold UniformReads at ur
  repeat (cases ‹_ ∧ _›)
  haveI : Nonempty x.G := ⟨x.alphabet.tapes.get ⟨0, x.alphabet.positive⟩⟩
  comp

set_option maxHeartbeats 64000000 in
theorem uniform_dealer : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (_ : UniformGates base v x),
    PComp base v R (fun inp : Leakage x.n x.m × (x.Seed × x.Seed) ×
        Table x .dealer × Norm x .dealer =>
      PackedConcrete.dealerSimulator x.tagDPF x.wordDPF x.store x.db x.words x.expand
        ⟨inp.2.1.1, inp.2.1.2⟩ inp.1 inp.2.2.1 inp.2.2.2) := by
  apply Exists.intro
  intro x base v g sg ug
  use_gates g
  have rd := sg.reads
  haveI := sg.index
  haveI := sg.prf
  haveI := sg.wiring
  use_reads rd
  haveI := ug.optIndex
  haveI := ug.optClient
  haveI := ug.optView
  haveI := ug.optShare
  haveI := ug.index
  haveI := ug.indexMux
  haveI := ug.expand
  have ur := ug.reads
  unfold UniformReads at ur
  repeat (cases ‹_ ∧ _›)
  haveI : Nonempty x.G := ⟨x.alphabet.tapes.get ⟨0, x.alphabet.positive⟩⟩
  comp

end Shark.EndToEnd
