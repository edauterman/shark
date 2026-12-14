import Shark.SimulatorCore

/-! The simulator's cost. `simulate` takes the disclosed indices, a uniform
    label table, an independent tape and the wire simulators' coins. With the
    disclosed indices and wire coins fixed, it is a circuit of one fixed
    polynomial size in the table and tape, plus the size of the wire replay. -/
namespace Shark.EndToEnd
open Circuits Games
open SecurityTheorem (Role)

/-- With the disclosed indices fixed, the simulator's core is a circuit of
    one fixed polynomial size in its label tables and tape. -/
theorem simulator_core : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (r : Role) (leak : Leakage x.n x.m),
    PComp base v R (fun kt : Table x r × Norm x r => simCore x r leak kt.1 kt.2) := by
  obtain ⟨R1, h1⟩ := simulator_data_first
  obtain ⟨R2, h2⟩ := simulator_data_second
  obtain ⟨R3, h3⟩ := simulator_dealer
  refine ⟨R1.add (R2.add R3), fun x base v g sg r leak => ?_⟩
  cases r with
  | data s =>
    cases s
    · exact (h1 x base v g sg leak).le (by simp only [Poly.eval]; omega)
    · exact (h2 x base v g sg leak).le (by simp only [Poly.eval]; omega)
  | dealer => exact (h3 x base v g sg leak).le (by simp only [Poly.eval]; omega)

/-- With the disclosed indices and the wire coins fixed, the simulator is a
    circuit of one fixed polynomial size in its label tables and tape, plus
    the size of the wire replay. -/
theorem simulator_cost : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (_ : SimGates base v x) (r : Role) (e : Instantiation x r)
    (c : Nat) (_ : Replays x r base e c) (leak : Leakage x.n x.m) (cs : List x.Coin),
    Computable base (R.eval v + c)
      (fun kt : Table x r × Norm x r => simulate x r e.sim leak kt.1 kt.2 cs) := by
  obtain ⟨R, h⟩ := simulator_core
  refine ⟨R, fun x base v g sg r e c rep leak cs => ?_⟩
  obtain ⟨C1, e1, s1⟩ := h x base v g sg r leak
  obtain ⟨C2, e2, s2⟩ := rep cs
  refine ⟨.comp C1 (.comp C2 (.pair (.const x.known) .id)), ?_, ?_⟩
  · funext kt
    simp only [Circuit.eval, e1, e2]
    rfl
  · simp only [Circuit.size]
    omega

end Shark.EndToEnd
