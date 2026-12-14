import Shark.UniformCost

/-! A check on the cost model: the gate catalogue does not force any free
    computation.

    `unitBasis` has every function as a gate at cost one. It is not a model
    of efficient computation, and the hardness assumptions are false for it.
    Its use is narrow. Every gate in it costs one unit, so by
    `Circuit.gates_le_size` a circuit's size bounds its number of gates, and
    `catalogue_unitBasis` shows that it nevertheless satisfies the whole
    catalogue the top-level theorems assume. So no hypothesis of those
    theorems can only be met by a gate of cost zero. -/
namespace Shark.Protocol
open Circuits EndToEnd

/-- Every function is a gate and every gate costs one unit. -/
def unitBasis : Basis := ⟨fun A B _ _ => A → B, fun g => g, fun _ => 1⟩

theorem unitBasis_positive {A B : Type} [Shape A] [Shape B] (g : unitBasis.Gate A B) : 1 ≤ unitBasis.cost g :=
  Nat.le_refl 1

/-- In `unitBasis` a circuit of size `s` has at most `s` gates. -/
theorem unitBasis_gates {A B : Type} [Shape A] [Shape B] (C : Circuit unitBasis A B) : C.gates ≤ C.size :=
  Circuit.gates_le_size unitBasis_positive C

theorem unitBasis_has {A B : Type} [Shape A] [Shape B] (f : A → B) {c : Nat} (h : 1 ≤ c) : unitBasis.Has f c :=
  ⟨f, rfl, h⟩

/-- Offers every gate of the catalogue at unit cost. -/
macro "unit_gates" : tactic =>
  `(tactic| repeat' (first
      | exact unitBasis_has _ ‹1 ≤ _›
      | assumption
      | intro _
      | constructor))

/-- The whole catalogue holds in `unitBasis` once the unit cost is at least
    one and the size variables bound the dimensions. -/
theorem catalogue_unitBasis (M : Model) (v : Nat → Nat) (unit : 1 ≤ v 0) (slots : M.m ≤ v 1)
    (blocks : M.n ≤ v 2) (words : M.d ≤ v 3) : Catalogue unitBasis v M := by
  refine ⟨fun ks => ?_, fun ks => ?_, fun ks => ?_, ?_⟩
  · constructor <;> unit_gates
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold TapeReads; unit_gates
    · unit_gates
    · unit_gates
    · unit_gates
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unit_gates
    · unit_gates
    · unit_gates
    · unit_gates
    · unit_gates
    · unit_gates
    · unit_gates
    · unfold UniformReads; unit_gates
  · constructor <;> unit_gates

end Shark.Protocol
