/-! A wire shape belongs to an endpoint, not to the universe of Lean types.
    The class arguments are part of the indices in `Circuit`. Choosing two
    different shapes for the same Lean type does not identify their wires. -/
namespace Shark

/-- Public bounds controlling bounded prefixes and the choice of small index
    representation. No laws about the identity of Lean types are needed. -/
structure Nand.BitLayout where
  maxList : Nat
  maxIndex : Nat

namespace Circuits

/-- Individual bits that can be read from a represented value. An optional
    value normally has a presence bit. For a one-hot index the all-zero
    vector already represents absence. -/
class Shape (A : Type) where
  reads : Nand.BitLayout → (A → Bool) → Prop
  presence : Nand.BitLayout → Bool := fun _ => true

namespace Shape

@[instance_reducible] def ofReads {A : Type} (r : Nand.BitLayout → (A → Bool) → Prop) : Shape A where
  reads := r

@[instance_reducible] def via {A B : Type} (f : A → B) [s : Shape B] : Shape A where
  reads l p := ∃ q, s.reads l q ∧ p = fun a => q (f a)

instance : Shape Bool where
  reads _ p := p = id

instance : Shape Unit where
  reads _ _ := False

instance {A B : Type} [a : Shape A] [b : Shape B] : Shape (A × B) where
  reads l p :=
    (∃ q, a.reads l q ∧ p = fun x => q x.1) ∨ (∃ q, b.reads l q ∧ p = fun x => q x.2)

instance {I : Type} {A : I → Type} [s : ∀ i, Shape (A i)] : Shape ((i : I) → A i) where
  reads l p := ∃ i, ∃ q, (s i).reads l q ∧ p = fun x => q (x i)

instance {n : Nat} : Shape (Fin n) where
  reads l p := if n ≤ l.maxIndex then ∃ j, p = fun x => decide (x = j)
    else ∃ i : Fin (Nat.log2 n + 1), p = fun x => x.val.testBit i.val
  presence l := decide (l.maxIndex < n)

instance {n : Nat} : Shape (BitVec n) where
  reads _ p := ∃ i : Fin n, p = fun x => x.getLsbD i.val

instance {A : Type} [s : Shape A] : Shape (Option A) where
  reads l p := (s.presence l = true ∧ p = Option.isSome) ∨
    ∃ q, s.reads l q ∧ p = fun x => x.elim false q

instance {A B : Type} [a : Shape A] [b : Shape B] : Shape (A ⊕ B) where
  reads l p := p = Sum.elim (fun _ => false) (fun _ => true) ∨
    (∃ q, a.reads l q ∧ p = Sum.elim q (fun _ => false)) ∨
    (∃ q, b.reads l q ∧ p = Sum.elim (fun _ => false) q)

instance {A : Type} [Shape A] : Shape (List A) :=
  ofReads fun l p => ∃ i : Fin l.maxList, ∃ q : Option A → Bool,
    Shape.reads l q ∧ p = fun xs => q xs[i.val]?

end Shape
end Circuits
end Shark
