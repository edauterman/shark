import Shark.ReadLists

/-! Assemble the complete bit string from a polynomial number of reads.
    One decoder works across histories. It is an existence witness for
    losslessness and never enters a circuit or a reduction. -/
namespace Shark.Protocol
open Circuits Nand PaperPrivacy PrimitiveCalls

/-- If two possible real values agree on all reads, they must agree as
    structured values. There is no need for a bound on impossible values. -/
theorem Small.has_format {c : Setting} {V : Nat → Type} [∀ l, Shape (V l)]
    {L : Nat → BitLayout} (s : Small L V) (real : ∀ l, Requests c l → Law (V l))
    (sep : ∀ l q q' x y, x ∈ (real l q).samples → y ∈ (real l q').samples →
      (∀ g, Shape.reads (L l) g → g x = g y) → x = y) :
    Nonempty (ViewCode (c := c) L real) := by
  classical
  obtain ⟨ps, poly, mem⟩ := s
  let encode (l : Nat) (x : V l) : Bits (ps l).length := fun i => (ps l).get i x
  let pre (l : Nat) (b : Bits (ps l).length) (x : V l) :=
    (∃ q, x ∈ (real l q).samples) ∧ encode l x = b
  let decode (l : Nat) (b : Bits (ps l).length) :=
    if h : ∃ x, pre l b x then some h.choose else none
  refine ⟨⟨_, poly, encode, ?_, ?_, decode, ?_⟩⟩
  · intro l i
    exact (mem l _).mp (List.get_mem _ i)
  · intro l p hp
    obtain ⟨i, rfl⟩ := List.get_of_mem ((mem l p).mpr hp)
    exact ⟨.input i, fun _ _ _ => rfl⟩
  · intro l q x hx
    have found : ∃ y, pre l (encode l x) y := ⟨x, ⟨q, hx⟩, rfl⟩
    simp only [decode, dite_eq_left found]
    obtain ⟨⟨q', hy⟩, eq⟩ := found.choose_spec
    apply congrArg some
    apply sep l q' q _ _ hy hx
    intro p hp
    obtain ⟨i, rfl⟩ := List.get_of_mem ((mem l p).mpr hp)
    exact congrFun eq i

end Shark.Protocol
