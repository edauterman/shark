import Shark.BooleanGates
import Shark.UniformSim

/-! Gates for one-hot disclosures. Encode an absent index by n zero bits,
    and a present index by the corresponding unit vector. The representation
    does not assume a separate presence bit. -/
namespace Shark.Nand.BitLayout
open Circuits

variable {A B C : Type} [Shape A] [Shape B] [Shape C] {L : BitLayout} {v : Nat → Nat}

private theorem gate_as_circuit {f : A → B} (h : L.basis.Has f s) :
    Computable L.basis s f := by
  obtain ⟨g,hg,cg⟩ := h
  exact ⟨.gate g, hg, cg⟩

private theorem pair_circuit {f : A → B} {g : A → C} (h : Computable L.basis r f)
    (k : Computable L.basis s g) : Computable L.basis (r+s) (fun a => (f a, g a)) :=
  PComp.pair (v := fun _ => 0) (R := .const r) (Q := .const s) h k

/-- A gate is implemented when a circuit makes all its output bits available
    by projection. The circuit may retain auxiliary wires. -/
private theorem project_result {f : A → B} {g : A → C} (h : Computable L.basis r g)
    (bits : ∀ p, L.reads p → ∃ q, L.reads q ∧ ∀ a, p (f a) = q (g a))
    (positive : 1 ≤ s) (cost : r ≤ s) : L.basis.Has f s := by
  obtain ⟨d,rfl,cd⟩ := h
  refine (L.has_iff f s).mpr ⟨positive, ?_⟩
  intro X n e a ha
  obtain ⟨m,t,ct,ht⟩ := L.lower d e a ha
  refine ⟨m,t,Nat.le_trans ct (Nat.le_trans cd cost),fun p hp => ?_⟩
  obtain ⟨q,hq,hpq⟩ := bits p hp
  obtain ⟨i,hi⟩ := ht q hq
  exact ⟨i,fun x => (hi x).trans (hpq (a x)).symm⟩

variable (L)

/-- Comparing an index with a constant is exactly a projection. -/
theorem indexOps (index : ∀ p : Fin n → Bool, L.reads p ↔
    ∃ j, p = fun x => decide (x = j)) (positive : 1 ≤ v 0) :
    IndexOps L.basis v n := by
  refine ⟨fun j => L.has_projection _ (fun p hp => ?_) positive⟩
  rw [(L.boolean p).mp hp]
  exact (index _).mpr ⟨j,rfl⟩

section
variable (opt : ∀ p : Option (Fin n) → Bool, L.reads p ↔
    ∃ j, p = fun x => decide (x = some j))
include opt

private theorem encoded_bit (j : Fin n) :
    Computable L.basis 1 (fun x : Option (Fin n) => decide (x = some j)) := by
  apply gate_as_circuit
  refine L.has_projection _ (fun p hp => ?_) (Nat.le_refl _)
  rw [(L.boolean p).mp hp]
  exact (opt _).mpr ⟨j,rfl⟩

/-- Test presence by OR over all the bits. -/
private theorem present :
    Computable L.basis (n*4) (fun x : Option (Fin n) => x.isSome) := by
  have loop (is : List (Fin n)) : Computable L.basis (is.length*4)
      (fun x : Option (Fin n) => is.any fun j => decide (x = some j)) := by
    induction is with
    | nil => exact Computable.const L.basis false
    | cons i is ih =>
      have ops := L.boolOps (v := fun _ => 3) (Nat.le_refl _)
      have step := (pair_circuit (L.encoded_bit opt i) ih).comp (gate_as_circuit ops.or)
      simp only [List.length_cons, List.any_cons]
      exact step.mono (by omega)
  have e : (fun x : Option (Fin n) => x.isSome) =
      (fun x => (List.finRange n).any fun j => decide (x = some j)) := by
    funext x
    rw [Bool.eq_iff_iff, List.any_eq_true]
    cases x <;> simp
  rw [e]
  simpa only [List.length_finRange] using loop (List.finRange n)

/-- Retain the original vector and compute just one new bit, for the
    default index. On the all-zero input this bit is set to one. -/
private theorem get_default (index : ∀ p : Fin n → Bool, L.reads p ↔
    ∃ j, p = fun x => decide (x = j)) (d : Fin n) (cost : n*4 + 7 ≤ v 0) :
    L.basis.Has (fun x : Option (Fin n) => x.getD d) (v 0) := by
  have ops := L.boolOps (v := fun _ => 3) (Nat.le_refl _)
  have absent := (L.present opt).comp (gate_as_circuit ops.not)
  have replacement := (pair_circuit (L.encoded_bit opt d) absent).comp (gate_as_circuit ops.or)
  have keep : Computable L.basis 0 (id : Option (Fin n) → _) := ⟨.id, rfl, Nat.le_refl _⟩
  refine project_result (pair_circuit keep replacement) ?_ (by omega) (by omega)
  intro p hp
  obtain ⟨j,rfl⟩ := (index _).mp hp
  by_cases h : d = j
  · subst j
    refine ⟨Prod.snd, L.read_snd ((L.boolean id).mpr rfl), ?_⟩
    intro a
    cases a <;> simp
  · refine ⟨_, L.read_fst ((opt _).mpr ⟨j,rfl⟩), ?_⟩
    intro a
    cases a <;> simp [h]

/-- The guard operation masks each bit by the presence flag. -/
private theorem guard_index (index : ∀ p : Fin n → Bool, L.reads p ↔
    ∃ j, p = fun x => decide (x = j)) (cost : n*4 + 7 ≤ v 0) :
    L.basis.Has (fun x : Bool × Fin n => bif x.1 then some x.2 else none) (v 0) := by
  have ops := L.boolOps (v := fun _ => 3) (Nat.le_refl _)
  let bits := fun a : Bool × Fin n => fun j => a.1 && decide (a.2 = j)
  have each (j : Fin n) : Computable L.basis 4 (fun a => bits a j) := by
    have read := gate_as_circuit ((L.indexOps (v := fun _ => 1) index (Nat.le_refl _)).eq j)
    have left : Computable L.basis 0 (Prod.fst : Bool × Fin n → Bool) :=
      ⟨.fst,rfl,Nat.le_refl _⟩
    have right : Computable L.basis 0 (Prod.snd : Bool × Fin n → Fin n) :=
      ⟨.snd,rfl,Nat.le_refl _⟩
    exact (pair_circuit left (right.comp read)).comp (gate_as_circuit ops.and)
  have all : Computable L.basis (n*4) bits :=
    PComp.pi (v := fun _ => n) (R := .const 4) (f := bits) 0 (Nat.le_refl _) each
  refine project_result all ?_ (by omega) (by omega)
  intro p hp
  obtain ⟨j,rfl⟩ := (opt _).mp hp
  refine ⟨fun b => b j, (L.array _).mpr ⟨j,id,(L.boolean _).mpr rfl,rfl⟩, ?_⟩
  rintro ⟨b,i⟩
  cases b <;> simp [bits]

/-- This implements every option operation needed by the simulator for an
    index, for any n including zero. A comparison or mask takes one pass
    over the input bits. -/
theorem indexOptionOps (index : ∀ p : Fin n → Bool, L.reads p ↔
    ∃ j, p = fun x => decide (x = j)) (cost : n*4 + 7 ≤ v 0) :
    OptionOps L.basis v (Fin n) := by
  refine ⟨?_, fun d => L.get_default opt index d cost, L.guard_index opt index cost⟩
  exact project_result (L.present opt) (fun p hp => ⟨p,hp,fun _ => rfl⟩) (by omega) (by omega)

end
end Shark.Nand.BitLayout
