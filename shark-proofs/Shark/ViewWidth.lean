import Shark.ReadLists
import Shark.Operations

/-! Polynomially many readable bits for both complete interval views.
    Every tuple follows the field order of `ProtocolShapes`. The only
    lists in these views are stash histories, represented by a prefix of
    at most the public slot count. -/
namespace Shark.Protocol.Small
open Circuits (Shape Polynomial)
open StashDPF (Tag Word)
open SecurityTheorem (Role)

variable {L : Nat → Nand.BitLayout} {A : Nat → Type} [∀ l, Shape (A l)]

-- Read right-associated tuples in the same order as the record fields.
local infixr:65 " ⊙ " => Small.prod

private theorem rss (a : Small L A) : Small L (fun l => RSSWire.View (A l)) :=
  via _ (a ⊙ a ⊙ a ⊙ a ⊙ a)

private theorem triple (a : Small L A) : Small L (fun l => ArithmeticWire.Triple (A l)) :=
  via _ (a ⊙ a ⊙ a ⊙ a ⊙ a)

private theorem gate (a : Small L A) : Small L (fun l => ArithmeticWire.GateWire (A l)) :=
  via _ ((a ⊙ a) ⊙ (a ⊙ a) ⊙ a ⊙ (a ⊙ a) ⊙ (a ⊙ a) ⊙ (a ⊙ a) ⊙ a)

private theorem selector (a : Small L A) :
    Small L (fun l => ArithmeticWire.SelectorWire (A l)) :=
  via _ (a.gate ⊙ a.gate ⊙ a ⊙ a)

variable {k w : Nat → Nat}

private theorem client (i : Small L (fun l => BitVec (k l))) (b : Small L (fun l => Word (w l))) :
    Small L (fun l => ShareClientView (k l) (w l)) :=
  via _ (i ⊙ i ⊙ i ⊙ i ⊙ b ⊙ b ⊙ b)

private theorem share (i : Small L (fun l => BitVec (k l))) (b : Small L (fun l => Word (w l))) :
    Small L (fun l => ShareView (k l) (w l)) := by
  have server : Small L (fun l => ShareServerView (k l) (w l)) :=
    via _ (Small.bool L ⊙ i ⊙ b ⊙ b ⊙ b).option
  exact via _ (server ⊙ (client i b).option)

variable {M : Nat → Model}

private theorem lookup (m : Polynomial (fun l => (L l).maxList))
    (tag : Small L (fun l => Tag (M l).p)) (word : Small L (fun l => Word (M l).w))
    (tk : Small L (fun l => (M l).tagDPF.Key)) (wk : Small L (fun l => (M l).wordDPF.Key))
    (tc : Small L (fun l => (M l).tagDPF.Coins)) (wc : Small L (fun l => (M l).wordDPF.Coins)) :
    Small L (fun l => StashDPF.WireView (M l).tagDPF (M l).wordDPF) := by
  have party : Small L (fun _ => StashDPF.Party) := via _ (bool L ⊙ bool L)
  have rows := (tag ⊙ word ⊙ word).list m
  have answer : Small L (fun l => StashDPF.Answer (M l).p (M l).w) :=
    via _ (tag ⊙ word ⊙ word)
  have generator : Small L (fun l => StashDPF.Generator (M l).tagDPF (M l).wordDPF) :=
    via _ ((tag ⊙ tag) ⊙ (tc ⊙ wc) ⊙ (tk ⊙ wk) ⊙ (tk ⊙ wk))
  have evaluator : Small L (fun l => StashDPF.Evaluator (M l).tagDPF (M l).wordDPF) :=
    via _ ((tag ⊙ tag) ⊙ tag ⊙ (tk ⊙ wk) ⊙ answer)
  have handoff : Small L (fun l => StashDPF.Handoff (M l).w) :=
    via _ ((word ⊙ word ⊙ word).sum word)
  exact via _ (party ⊙ (tag ⊙ tag) ⊙ rows ⊙ generator ⊙ evaluator ⊙ evaluator ⊙
    handoff ⊙ answer.option)

private theorem address (pn : Polynomial (fun l => (M l).n))
    (pm : Polynomial (fun l => (M l).m)) :
    Small (fun l => (M l).layoutFor) (fun l => Addr (M l).n (M l).m) := by
  apply Small.sum
  · exact Small.fin (pn.add pm) ⟨_, pn, fun _ => Nat.le_of_lt Nat.lt_two_pow_self⟩
  · exact Small.fin (pn.add pm) ⟨_, pm, fun _ => Nat.le_of_lt Nat.lt_two_pow_self⟩

/-- A polynomial list of all readable bits exists for each role. This does
    not assume a serialization of the whole view. Only the opaque primitive
    types need their own polynomial lists. -/
theorem full (pn : Polynomial (fun l => (M l).n)) (pm : Polynomial (fun l => (M l).m))
    (pd : Polynomial (fun l => (M l).d)) (pk : Polynomial (fun l => (M l).k))
    (pw : Polynomial (fun l => (M l).w))
    (tags : ∃ w, Polynomial w ∧ ∀ l, (M l).p + 1 ≤ 2 ^ w l)
    (seed : Small (fun l => (M l).layoutFor) (fun l => (M l).Seed))
    (g : Small (fun l => (M l).layoutFor) (fun l => (M l).G))
    (d : Small (fun l => (M l).layoutFor) (fun l => (M l).D))
    (tk : Small (fun l => (M l).layoutFor) (fun l => (M l).tagDPF.Key))
    (wk : Small (fun l => (M l).layoutFor) (fun l => (M l).wordDPF.Key))
    (tc : Small (fun l => (M l).layoutFor) (fun l => (M l).tagDPF.Coins))
    (wc : Small (fun l => (M l).layoutFor) (fun l => (M l).wordDPF.Coins))
    (r : Role) :
    Small (fun l => (M l).layoutFor) (fun l => Channels.Known (M l).Seed × Full (M l) r) := by
  let L := fun l => (M l).layoutFor
  have known : Small L (fun l => Channels.Known (M l).Seed) := via _ (seed ⊙ seed)
  have tag : Small L (fun l => Tag (M l).p) := Small.fin (pn.add pm) tags
  have idx := Small.word L pk
  have word := Small.word L pw
  have scan := lookup (M := M) pm tag word tk wk tc wc
  cases r with
  | data _ =>
    have setup : Small L (fun l => AppendixB.DataSetup (M l).n (M l).m (M l).p (M l).w) :=
      via _ ((tag ⊙ tag ⊙ tag) ⊙ word.addrFn pn pm ⊙ tag.finFn pm ⊙ tag.finFn pm)
    have reply := word.gate ⊙ share idx word
    have slot : Small L (fun l => AppendixB.DataSlot (M l).tagDPF (M l).wordDPF (M l).k) :=
      via _ (idx ⊙ tag ⊙ tag ⊙ tag.rss ⊙ word.rss ⊙ scan ⊙ tag.selector ⊙ tag.selector ⊙ reply)
    have extra : Small L (fun l => VectorEpoch.Slot (M l).tagDPF (M l).wordDPF (M l).k) :=
      via _ (word.rss ⊙ scan ⊙ reply)
    exact known ⊙ (g.addrFn pn pm ⊙ setup ⊙ slot.finFn pm) ⊙
      (word.addrFn pn pm ⊙ extra.finFn pm).finFn pd
  | dealer =>
    have table := (address (M := M) pn pm).addrFn pn pm
    have layout : Small L (fun l => Layout (M l).n (M l).m) := via _ (table ⊙ table)
    have triples := tag.triple ⊙ tag.triple
    have clientView := (client idx word).option
    have dealer : Small L (fun l => ArithmeticWire.DealerView (Tag (M l).p) (M l).k (M l).w) :=
      via _ ((triples ⊙ triples) ⊙ tag ⊙ word.triple ⊙ clientView)
    have setup := tag ⊙ word.addrFn pn pm ⊙ tag.finFn pm
    have slot := tag.rss ⊙ word.rss ⊙ scan ⊙ dealer
    have extra := word.rss ⊙ scan ⊙ word.triple ⊙ clientView
    exact known ⊙ setup ⊙ (d ⊙ layout ⊙ slot.finFn pm) ⊙
      ((word ⊙ word).addrFn pn pm ⊙ extra.finFn pm).finFn pd

end Shark.Protocol.Small
