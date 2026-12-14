import Shark.BitCompiler

/-! Regression checks for endpoint representations.

    The projections in the two audit examples compile with no gates for
    every public layout. Even if one postulates the proposed equalities
    of value types and their action on values, the corresponding endpoint
    shapes are provably different. These tests assume no type inequalities. -/
namespace Shark.Nand.ShapeChecks
open Circuits

variable (L : BitLayout)

def one (b : Bool) : Bits 1 := fun _ => b
def two (x y : Bool) : Bits 2 := wireCons x (one y)

private theorem boolBits : ∀ i, L.reads (fun b => one b i) :=
  fun _ => (L.boolean id).mpr rfl

/-- A Boolean paired with the unique unit value needs only the Boolean wire. -/
theorem pair_unit (L : BitLayout) :
    L.Holds (fun x : Bool × Unit => one x.1) id ∧
    ∃ d : Net 1 1, d.size ≤ 0 ∧ ∀ x : Bool × Unit, d.run (one x.1) = one x.1 := by
  have input : L.Holds (fun x : Bool × Unit => one x.1) id := by
    intro p hp
    rcases (L.product p).mp hp with ⟨q,h,rfl⟩ | ⟨q,h,rfl⟩
    · rw [(L.boolean q).mp h]
      exact ⟨.input 0, fun _ => rfl⟩
    · exact False.elim h
  have small : Computable L.basis 0 (@Prod.fst Bool Unit) := ⟨.fst, rfl, Nat.le_refl _⟩
  exact ⟨input, L.compile small input one (boolBits L)⟩

/-- On a pair of bits the first projection is a wire. -/
theorem pair_bool (L : BitLayout) :
    L.Holds (fun x : Bool × Bool => two x.1 x.2) id ∧
    ∃ d : Net 2 1, d.size ≤ 0 ∧ ∀ x : Bool × Bool, d.run (two x.1 x.2) = one x.1 := by
  have input : L.Holds (fun x : Bool × Bool => two x.1 x.2) id := by
    intro p hp
    rcases (L.product p).mp hp with ⟨q,h,rfl⟩ | ⟨q,h,rfl⟩
    · rw [(L.boolean q).mp h]
      exact ⟨.input 0, fun _ => rfl⟩
    · rw [(L.boolean q).mp h]
      exact ⟨.input 1, fun _ => rfl⟩
  have small : Computable L.basis 0 (@Prod.fst Bool Bool) := ⟨.fst, rfl, Nat.le_refl _⟩
  exact ⟨input, L.compile small input one (boolBits L)⟩

/-- On a two-entry table, reading either position is also a wire. -/
theorem array_bool (L : BitLayout) (j : Bool) :
    L.Holds (fun f : Bool → Bool => two (f false) (f true)) id ∧
    ∃ d : Net 2 1, d.size ≤ 0 ∧ ∀ f : Bool → Bool,
      d.run (two (f false) (f true)) = one (f j) := by
  have input : L.Holds (fun f : Bool → Bool => two (f false) (f true)) id := by
    intro p hp
    obtain ⟨i, q, h, rfl⟩ := (L.array p).mp hp
    rw [(L.boolean q).mp h]
    cases i with
    | false => exact ⟨.input 0, fun _ => rfl⟩
    | true => exact ⟨.input 1, fun _ => rfl⟩
  have small : Computable L.basis 0 (fun f : Bool → Bool => f j) :=
    ⟨.app j, rfl, Nat.le_refl _⟩
  exact ⟨input, L.compile small input one (boolBits L)⟩

private theorem zero_pin {A : Type} [Shape A] {n : Nat} {e : A → Bits n} {f : A → Bool}
    (input : L.Holds e id) (small : Computable L.basis 0 f) :
    ∃ i : Pin n, ∀ a, i.run (e a) = f a := by
  obtain ⟨d, cost, run⟩ := L.compile small input one (boolBits L)
  cases d with
  | nand => simp at cost
  | output pins => exact ⟨pins 0, fun a => congrFun (run a) 0⟩

/-- A flip cannot be obtained by wiring alone, even indirectly through an
    arbitrary intermediate shape. -/
theorem flip_cost (L : BitLayout) :
    ¬ Computable L.basis 0 (fun a : Bool × Unit => !a.1) := by
  intro small
  obtain ⟨i, hi⟩ := zero_pin L (pair_unit L).1 small
  cases i with
  | fixed => exact Bool.noConfusion ((hi (false, ())).symm.trans (hi (true, ())))
  | input => exact Bool.noConfusion (hi (false, ()))

/-- Likewise, XOR needs gates. These two lower bounds do not postulate any
    type equalities or any constraints beyond the concrete NAND basis. -/
theorem xor_cost (L : BitLayout) :
    ¬ Computable L.basis 0 (fun a : Bool × Bool => a.1 != a.2) := by
  intro small
  obtain ⟨i, hi⟩ := zero_pin L (pair_bool L).1 small
  cases i with
  | fixed => exact Bool.noConfusion ((hi (false, false)).symm.trans (hi (true, false)))
  | input j =>
    have eq := hi (true, true)
    match j with
    | ⟨0, _⟩ => exact Bool.noConfusion eq
    | ⟨_+1, _⟩ => exact Bool.noConfusion eq

/-- Transport preserves projections only when the endpoint representations
    also match. This was implicit in a universe-wide choice of representation. -/
private theorem transport {A B : Type} [a : Shape A] [b : Shape B] (h : A = B)
    (same : HEq a b) {p : B → Bool} (hp : L.reads p) :
    L.reads (fun x : A => p (cast h x)) := by
  cases h
  cases eq_of_heq same
  exact hp

/-- A type equality that flips the bit would fail to preserve the shape.
    This conclusion makes no claim about the existence of such an equality. -/
theorem flip_changes_shape (h : (Bool × Unit) = Bool)
    (flip : ∀ x : Bool × Unit, cast h x = !x.1) :
    ¬ HEq (inferInstance : Shape (Bool × Unit)) (inferInstance : Shape Bool) := by
  intro same
  let layout := BitLayout.interval 1 1
  have bit := transport layout h same ((layout.boolean id).mpr rfl)
  rcases (layout.product _).mp bit with ⟨q,hq,e⟩ | ⟨_,hq,_⟩
  · have eq := congrFun e (true, ())
    rw [(layout.boolean q).mp hq] at eq
    simp [flip] at eq
  · exact hq

/-- Likewise, an identification that turns table lookup into XOR cannot
    identify the two shapes. Neither projection computes XOR. -/
theorem xor_changes_shape (h : (Bool × Bool) = (Bool → Bool))
    (xor : ∀ x : Bool × Bool, cast h x true = (x.1 != x.2)) :
    ¬ HEq (inferInstance : Shape (Bool × Bool)) (inferInstance : Shape (Bool → Bool)) := by
  intro same
  let layout := BitLayout.interval 1 1
  have lookup : layout.reads (fun f : Bool → Bool => f true) :=
    (layout.array _).mpr ⟨true, id, (layout.boolean id).mpr rfl, rfl⟩
  have bit := transport layout h same lookup
  rcases (layout.product _).mp bit with ⟨q,hq,e⟩ | ⟨q,hq,e⟩ <;>
    have eq := congrFun e (true, true) <;>
    rw [(layout.boolean q).mp hq] at eq <;>
    simp [xor] at eq

end Shark.Nand.ShapeChecks
