import Shark.BitSecurity

/-! Representation of the entire random input to both simulators.
    A polynomial-width code for these tapes follows from the opaque-field
    representations and the public dimensions. This is independent of the
    remaining cost of decoding a rank into a tape. -/
namespace Shark.Protocol
open Circuits (Polynomial Shape)
open Nand (BitLayout InputCode)
open StashDPF (Tag Word)
variable {M : Nat → Model}

namespace Compact
variable {L : Nat → BitLayout} {A : Nat → Type} [∀ l, Shape (A l)]

private theorem via {B : Nat → Type} (f : ∀ l, B l → A l) (a : Compact L A)
    (inj : ∀ l x y, f l x = f l y → x = y) :
    @Compact L B (fun l => Shape.via (f l)) :=
  @Compact.mk L B (fun l => Shape.via (f l)) (Small.via f a.small)
    (fun l => Separates.via (a.sep l) (inj l))

private theorem rss (a : Compact L A) : Compact L (fun l => AppendixB.RssTape (A l)) :=
  via _ (a.prod (a.prod a)) (by intro l x y; cases x; cases y; simp)

private theorem noise (a : Compact L A) : Compact L (fun l => ArithmeticWire.Noise (A l)) :=
  via _ (a.prod (a.prod (a.prod a))) (by intro l x y; cases x; cases y; simp)

private theorem triple (a : Compact L A) : Compact L (fun l => ArithmeticWire.Triple (A l)) :=
  via _ (a.prod (a.prod (a.prod (a.prod a)))) (by intro l x y; cases x; cases y; simp)

private theorem layout (pn : Polynomial (fun l => (M l).n))
    (pm : Polynomial (fun l => (M l).m)) :
    Compact (wireLayout M) (fun l => Layout (M l).n (M l).m) := by
  have nr : Small (wireLayout M) (fun l => Fin (M l).n) :=
    Small.fin (pn.add pm) ⟨_, pn, fun _ => Nat.le_of_lt Nat.lt_two_pow_self⟩
  have mr : Small (wireLayout M) (fun l => Fin (M l).m) :=
    Small.fin (pn.add pm) ⟨_, pm, fun _ => Nat.le_of_lt Nat.lt_two_pow_self⟩
  have table := (nr.sum mr).addrFn pn pm
  exact ⟨Small.via _ (table.prod table), fun _ =>
    Separates.iso ((Separates.fin _).sum (Separates.fin _))⟩

/-- A dependent array with two lanes for tags and two for words. Each
    coordinate uses the representation of its own generation coins. -/
private theorem lanes (e : LeafCodes M) :
    Compact (wireLayout M) (fun l => (j : StashDPF.Lane) → j.Coin (M l).tagDPF (M l).wordDPF) := by
  constructor
  · obtain ⟨ts, pt, ht⟩ := e.tagCoins.small
    obtain ⟨ws, pw, hw⟩ := e.wordCoins.small
    refine ⟨fun l =>
      (ts l).map (fun g x => g (x .leftTag)) ++
      (ws l).map (fun g x => g (x .leftWord)) ++
      (ts l).map (fun g x => g (x .rightTag)) ++
      (ws l).map (fun g x => g (x .rightWord)), ?_, ?_⟩
    · simpa using pt.add (pw.add (pt.add pw))
    intro l p
    simp only [List.mem_append, List.mem_map, ht, hw]
    constructor
    · rintro (((⟨g,h,rfl⟩ | ⟨g,h,rfl⟩) | ⟨g,h,rfl⟩) | ⟨g,h,rfl⟩)
      · exact ⟨.leftTag, g, h, rfl⟩
      · exact ⟨.leftWord, g, h, rfl⟩
      · exact ⟨.rightTag, g, h, rfl⟩
      · exact ⟨.rightWord, g, h, rfl⟩
    · rintro ⟨j,g,h,rfl⟩
      cases j with
      | leftTag => exact .inl (.inl (.inl ⟨g,h,rfl⟩))
      | leftWord => exact .inl (.inl (.inr ⟨g,h,rfl⟩))
      | rightTag => exact .inl (.inr ⟨g,h,rfl⟩)
      | rightWord => exact .inr ⟨g,h,rfl⟩
  · intro l x y h
    funext j
    have sep : Separates (wireLayout M l) (j.Coin (M l).tagDPF (M l).wordDPF) := by
      cases j <;> first | exact e.tagCoins.sep l | exact e.wordCoins.sep l
    exact sep _ _ fun p hp => h _ ⟨j,p,hp,rfl⟩

end Compact

local infixr:65 " ⊙ " => Compact.prod

namespace LeafCodes
variable (e : LeafCodes M)
    (pn : Polynomial (fun l => (M l).n)) (pm : Polynomial (fun l => (M l).m))
    (pd : Polynomial (fun l => (M l).d)) (pk : Polynomial (fun l => (M l).k))
    (pw : Polynomial (fun l => (M l).w))
    (tags : ∃ w, Polynomial w ∧ ∀ l, (M l).p + 1 ≤ 2 ^ w l)

include e pn pm pd pk pw tags

/-- Both complete tapes admit polynomially many distinguishing bit reads.
    The proof includes both directions of the shuffling permutation, all
    generation coins, and every extra payload word. -/
theorem simTapes :
    Compact (wireLayout M) (fun l => DataSimCoins (M l)) ∧
    Compact (wireLayout M) (fun l => DealerSimCoins (M l)) := by
  let L := wireLayout M
  have tag : Compact L (fun l => Tag (M l).p) :=
    ⟨Small.fin (pn.add pm) tags, fun _ => Separates.fin _⟩
  have word : Compact L (fun l => Word (M l).w) :=
    ⟨Small.word _ pw, fun _ => Separates.word _⟩
  have idx : Compact L (fun l => Word (M l).k) :=
    ⟨Small.word _ pk, fun _ => Separates.word _⟩
  have front : Compact L (fun l => StashDPF.Front (M l).tagDPF (M l).wordDPF) :=
    Compact.via _ ((tag ⊙ tag) ⊙ (e.tagCoins ⊙ e.wordCoins) ⊙ (tag ⊙ tag) ⊙ tag ⊙ tag)
      (by intro l x y; cases x; cases y; simp)
  have lookups := ((front ⊙ Compact.lanes e) ⊙ word).finFn pm
  have layout := Compact.layout (M := M) pn pm
  have labels := e.labels.addrFn pn pm
  have seeds := e.seed ⊙ e.seed
  have keys := tag ⊙ tag ⊙ tag
  have blocks := word.addrFn pn pm
  have flags := tag.finFn pm
  have masks := word.finFn pm
  constructor
  · have setup : Compact L (fun l => AppendixB.DataSetup (M l).n (M l).m (M l).p (M l).w) :=
      Compact.via _ (keys ⊙ blocks ⊙ flags ⊙ flags)
        (by intro l x y; cases x; cases y; simp)
    have selector := (tag ⊙ tag.noise) ⊙ tag ⊙ tag.noise
    have gate := word ⊙ word.noise
    have slot : Compact L (fun l => AppendixB.DataSlotCoins (M l).p (M l).k (M l).w) :=
      Compact.via _ (idx ⊙ tag ⊙ tag ⊙ tag.rss ⊙ word.rss ⊙ (selector ⊙ selector) ⊙ gate ⊙ word)
        (by intro l x y; cases x; cases y; simp)
    have coins : Compact L (fun l =>
        AppendixB.DataCoins (M l).tagDPF (M l).wordDPF (M l).n (M l).m (M l).k) :=
      Compact.via _ (setup ⊙ slot.finFn pm ⊙ lookups)
        (by intro l x y; cases x; cases y; simp)
    have extra := (((blocks ⊙ masks) ⊙ word.rss.finFn pm) ⊙ masks) ⊙ gate.finFn pm
    exact seeds ⊙ ((labels ⊙ labels) ⊙ layout) ⊙ coins ⊙ extra.finFn pd
  · have shares : Compact L (fun l => Shares (M l)) :=
      Compact.via _ (keys ⊙ blocks ⊙ flags ⊙ flags ⊙ flags ⊙ flags)
        (by intro l x y; cases x; cases y; simp)
    have pair := tag.triple ⊙ tag.triple
    have slot : Compact L (fun l => AppendixB.DealerSlotCoins (M l).p (M l).k (M l).w) :=
      Compact.via _ (tag.rss ⊙ word.rss ⊙ (pair ⊙ pair) ⊙ word.triple ⊙ idx ⊙ word)
        (by intro l x y; cases x; cases y; simp)
    have coins : Compact L (fun l =>
        AppendixB.DealerCoins (M l).tagDPF (M l).wordDPF (M l).m (M l).k) :=
      Compact.via _ (slot.finFn pm ⊙ lookups)
        (by intro l x y; cases x; cases y; simp)
    have helper : Compact L (fun l => VectorDealer.SlotCoins (M l).w) :=
      Compact.via _ (word.rss ⊙ word ⊙ word.triple)
        (by intro l x y; cases x; cases y; simp)
    have extra := (blocks ⊙ helper.finFn pm) ⊙ masks
    exact seeds ⊙ shares ⊙ ((e.db ⊙ layout) ⊙ labels) ⊙ coins ⊙ extra.finFn pd

theorem tapeCodes :
    Nonempty (InputCode (wireLayout M) (fun l => DataSimCoins (M l))) ∧
    Nonempty (InputCode (wireLayout M) (fun l => DealerSimCoins (M l))) := by
  obtain ⟨data, dealer⟩ := e.simTapes pn pm pd pk pw tags
  exact ⟨⟨data.inputCode⟩, ⟨dealer.inputCode⟩⟩

end LeafCodes
end Shark.Protocol
