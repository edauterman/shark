import Shark.Gates

/-! From a view to the complete observation. The wire simulators are replayed
    on what the view shows them, in schedule order. This is one circuit of
    fixed polynomial size acting on a view held on wires, so each reduction
    only has to build its view. -/
namespace Shark.EndToEnd
open Circuits Games
open SecurityTheorem (Role)

variable (x : Parameters)

/-- A view together with the simulated wires it determines. -/
def observed (r : Role) (e : Instantiation x r) (cs : List x.Coin) (view : View x r) :
    View x r × Wire x :=
  (view, PrimitiveBoundary.decode e.sim (ports x r view) cs)

theorem observed_data : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (s : Beaver.Side) (e : Instantiation x (.data s))
    (_ : SimOps base v e.sim) (cs : List x.Coin),
    PComp base v R (observed x (.data s) e cs) := by
  apply Exists.intro
  intro x base v g s e so cs
  use_gates g
  haveI := so
  comp

theorem observed_dealer : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (e : Instantiation x .dealer) (_ : SimOps base v e.sim)
    (cs : List x.Coin),
    PComp base v R (observed x .dealer e cs) := by
  apply Exists.intro
  intro x base v g e so cs
  use_gates g
  haveI := so
  comp

/-- Replaying the wire simulators on a view costs one fixed polynomial. -/
theorem observed_cost : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (r : Role) (e : Instantiation x r) (_ : SimOps base v e.sim)
    (cs : List x.Coin), PComp base v R (observed x r e cs) := by
  obtain ⟨R1, h1⟩ := observed_data
  obtain ⟨R2, h2⟩ := observed_dealer
  refine ⟨R1.add R2, fun x base v g r e so cs => ?_⟩
  cases r with
  | data s => exact (h1 x base v g s e so cs).weaken R2
  | dealer => exact (h2 x base v g e so cs).weaken' R1

/-- Replaying the wire simulators on a view is a circuit of size at most `c`. -/
def Replays (x : Parameters) (r : Role) (base : Basis) (e : Instantiation x r) (c : Nat) : Prop :=
  ∀ cs : List x.Coin, Computable base c (observed x r e cs)

/-- With one gate per wire-simulator call, the replay has polynomial size. -/
theorem replays_of_simOps : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (r : Role) (e : Instantiation x r) (_ : SimOps base v e.sim),
    Replays x r base e (R.eval v) := by
  obtain ⟨R, h⟩ := observed_cost
  exact ⟨R, fun x base v g r e so cs => h x base v g r e so cs⟩

theorem Wraps.mono {x : Parameters} {r : Role} {base : Basis} {t : Trial x r} {Y : Type} [Shape Y]
    {f : Y → Bool} {b b' : Nat} (w : Wraps x r base t b f) (le : b ≤ b') : Wraps x r base t b' f := by
  obtain ⟨a, B, hb, hf⟩ := w
  exact ⟨a, B, Nat.le_trans hb le, hf⟩

/-- A test that is the trial's test after a circuit. -/
theorem Wraps.of_comp {x : Parameters} {r : Role} {base : Basis} {t : Trial x r} {Y : Type} [Shape Y]
    {b : Nat} {f : Y → Bool} {F : Y → View x r × Wire x} (a : t.Aux)
    (h : Computable base b F) (eq : ∀ y, f y = testAt x r t a (F y)) : Wraps x r base t b f := by
  obtain ⟨C, hC, hs⟩ := h
  exact ⟨a, C, hs, fun y => by rw [eq y, hC]⟩

/-- A test that is the trial's test on the observation of a computed view. -/
theorem Wraps.of_view {x : Parameters} {r : Role} {base : Basis} {t : Trial x r} {Y : Type} [Shape Y]
    {b c : Nat} {f : Y → Bool} {F : Y → View x r} {e : Instantiation x r} {cs : List x.Coin}
    (a : t.Aux) (h : Computable base b F) (ho : Computable base c (observed x r e cs))
    (eq : ∀ y, f y = testAt x r t a (observed x r e cs (F y))) : Wraps x r base t (b + c) f :=
  Wraps.of_comp a (Computable.comp h ho) eq

end Shark.EndToEnd
