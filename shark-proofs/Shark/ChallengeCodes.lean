import Shark.ViewSeparation
import Shark.ViewWidth

/-! Encodings for the seven primitive challenges. Each encoding must be
    injective and expose every wire needed by a typed reduction. Enumerating
    the declared reads gives such encodings from local representation bounds.
    Callers may instead supply their preferred encodings. -/
namespace Shark.Protocol
open Circuits Nand

/-- The two public bounds used by the structural shapes. -/
def wireLayout (M : Nat → Model) (l : Nat) : BitLayout := (M l).layoutFor

structure Compact (L : Nat → BitLayout) (A : Nat → Type) [∀ l, Shape (A l)] : Prop where
  small : Small L A
  sep : ∀ l, Separates (L l) (A l)

structure Challenges (M : Nat → Model) where
  db : InputCode (wireLayout M) (fun l => Tags.Table (M l).n (M l).m (M l).G)
  stash : InputCode (wireLayout M) (fun l => Fin (M l).n → (M l).G)
  pad : InputCode (wireLayout M) (fun l => Fin (M l).m → (M l).G)
  tagKey : InputCode (wireLayout M) (fun l => (M l).tagDPF.Key)
  wordKey : InputCode (wireLayout M) (fun l => (M l).wordDPF.Key)
  dataStream : InputCode (wireLayout M)
    (fun l => PackedSeeds.DataStream (M l).d (M l).m (M l).p (M l).w)
  dealerStream : InputCode (wireLayout M)
    (fun l => PackedSeeds.DealerStream (M l).d (M l).m (M l).p (M l).w)

namespace Compact

/-- Assigning the bits of an ordinary injective encoding to an opaque
    type suffices for the local size and separation conditions. -/
theorem ofBits {A : Nat → Type} {n : Nat → Nat} (L : Nat → BitLayout)
    (enc : ∀ l, A l → Bits (n l)) (poly : Polynomial n)
    (inj : ∀ l, Function.Injective (enc l)) :
    @Compact L A (fun l => Shape.via (enc l)) :=
  @Compact.mk L A (fun l => Shape.via (enc l))
    (Small.via enc ((Small.bool L).finFn poly))
    (fun l => Separates.via (f := enc l) Separates.bool.array (fun _ _ h => inj l h))

variable {L : Nat → BitLayout} {A B : Nat → Type}
    [∀ l, Shape (A l)] [∀ l, Shape (B l)] {n m : Nat → Nat}

theorem prod (a : Compact L A) (b : Compact L B) : Compact L (fun l => A l × B l) :=
  ⟨a.small.prod b.small, fun l => (a.sep l).prod (b.sep l)⟩

theorem finFn (a : Compact L A) (pn : Polynomial n) :
    Compact L (fun l => Fin (n l) → A l) :=
  ⟨a.small.finFn pn, fun l => (a.sep l).array⟩

theorem addrFn (a : Compact L A) (pn : Polynomial n) (pm : Polynomial m) :
    Compact L (fun l => Addr (n l) (m l) → A l) :=
  ⟨a.small.addrFn pn pm, fun l => (a.sep l).array⟩

/-- Use the polynomial list as the input wires. Every readable bit has a
    fixed position, and agreement at all positions implies equality.
    Choosing a list gives a nonuniform code, with no algorithm assumed for
    computing an ordering of the reads. -/
noncomputable def inputCode (a : Compact L A) : InputCode L A where
  width l := (a.small.choose l).length
  poly := a.small.choose_spec.1
  encode l x i := (a.small.choose l).get i x
  inj l := by
    intro x y h
    apply a.sep l x y
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((a.small.choose_spec.2 l p).mpr hp)
    exact congrFun h i
  pins l := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((a.small.choose_spec.2 l p).mpr hp)
    exact ⟨.input i, fun _ => rfl⟩

/-- Conversely, every bit of this particular code is a declared read. -/
theorem inputCode_reads (a : Compact L A) (l : Nat) (i : Fin (a.inputCode.width l)) :
    (L l).reads (fun x => a.inputCode.encode l x i) :=
  (a.small.choose_spec.2 l _).mp (List.get_mem (a.small.choose l) i)

end Compact

/-- Construct all seven challenge encodings. The streams consist of bounded
    tables of ring elements and words, including every extra payload word. -/
noncomputable def Challenges.ofCompact {M : Nat → Model}
    (pn : Polynomial (fun l => (M l).n)) (pm : Polynomial (fun l => (M l).m))
    (pd : Polynomial (fun l => (M l).d)) (pw : Polynomial (fun l => (M l).w))
    (tags : ∃ w, Polynomial w ∧ ∀ l, (M l).p + 1 ≤ 2 ^ w l)
    (g : Compact (wireLayout M) (fun l => (M l).G))
    (tk : Compact (wireLayout M) (fun l => (M l).tagDPF.Key))
    (wk : Compact (wireLayout M) (fun l => (M l).wordDPF.Key)) : Challenges M := by
  have tag : Compact (wireLayout M) (fun l => StashDPF.Tag (M l).p) :=
    ⟨Small.fin (pn.add pm) tags, fun _ => Separates.fin _⟩
  have word : Compact (wireLayout M) (fun l => StashDPF.Word (M l).w) :=
    ⟨Small.word _ pw, fun _ => Separates.word _⟩
  have data := ((tag.prod word).finFn pm).prod ((word.finFn pm).finFn pd)
  have dealer := (((tag.prod word).prod word).finFn pm).prod (((word.prod word).finFn pm).finFn pd)
  exact ⟨(g.addrFn pn pm).inputCode, (g.finFn pn).inputCode, (g.finFn pm).inputCode,
    tk.inputCode, wk.inputCode, data.inputCode, dealer.inputCode⟩

end Shark.Protocol
