import Shark.Protocol

/-! Wire shapes for the concrete protocol and intermediate reductions.

    A record uses the bits of its listed fields. A sum includes the
    constructor and the fields of the selected branch. Opaque keys and
    seeds carry their own representations in the primitive parameters.
    These instances select representations when building circuits. They
    assert no uniqueness principle about types or their bit encodings. -/
namespace Shark
open Circuits (Shape)
open StashDPF (Scheme Tag Word)
open SecurityTheorem (Role)

instance {A B : Type} [Shape A] [Shape B] : Shape (Iso A B) :=
  Shape.via fun x => (x.toFun, x.invFun)

instance : Shape Beaver.Side :=
  Shape.via fun x => match x with | .first => false | .second => true

instance : Shape (ShareClientView q b) :=
  Shape.via fun x =>
    (x.index, x.coins, x.queryFirst, x.querySecond, x.replyFirst, x.replySecond, x.output)

instance : Shape (ShareServerView q b) :=
  Shape.via fun x => match x with
    | .shuffler => none
    | .first a b c d => some (false, a, b, c, d)
    | .second a b c d => some (true, a, b, c, d)

instance : Shape (ShareView q b) :=
  Shape.via fun x => (x.server, x.client)

namespace StashDPF

instance : Shape Party :=
  Shape.via fun x => match x with
    | .dealer => (false, false)
    | .one => (false, true)
    | .two => (true, false)

instance : Shape (Answer p w) :=
  Shape.via fun x => (x.flagTag, x.flagWord, x.block)

instance : Shape (Handoff w) :=
  Shape.via fun x => match x with
    | .dealer a b c => Sum.inl (a, b, c)
    | .data a => Sum.inr a

variable {T : Scheme (Tag p) (Tag p)} {W : Scheme (Tag p) (Word w)}

instance : Shape (Front T W) :=
  Shape.via fun x => (x.genPair, x.genSeed, x.leftMasks, x.rightMasks)

instance : Shape (Generator T W) :=
  Shape.via fun x => (x.incoming, x.seeds, x.sent)

instance : Shape (Evaluator T W) :=
  Shape.via fun x => (x.masks, x.sent, x.received, x.result)

instance : Shape (WireView T W) :=
  Shape.via fun x =>
    (x.role, x.localQuery, x.rows, x.generator, x.left, x.right, x.handoff, x.output)

end StashDPF

namespace Channels

instance {Seed : Type} [Shape Seed] : Shape (Known Seed) :=
  Shape.via fun x => (x.prev, x.next)

instance : Shape (Draw p w) :=
  Shape.via fun x => (x.rssTag, x.rssBlock, x.reply)

instance : Shape (LocalArgument m k) :=
  Shape.via fun x => match x with
    | .query a => Sum.inl a
    | .publicSlot i => Sum.inr i

instance : Shape (GoldPort m k p) :=
  Shape.via fun x => match x with
    | .dealer => none
    | .data a b c => some (a, b, c)

instance : Shape (Plain k w) :=
  Shape.via fun x => match x with
    | .query s => Sum.inl s
    | .reply s => Sum.inr s

end Channels

/-- The additional primitive call records are fixed by the public schedule
    in the ideal-channel model. No bits need to be computed for these
    internal placeholders. This instance does not apply to the endpoint
    views, which have their own shapes and must be faithfully serialized. -/
instance {GW TW : Type} : Shape (PrimitiveBoundary.Wire m GW TW) where
  reads _ _ := False
  presence _ := false

section
variable {R : Type} [Shape R]

instance : Shape (ArithmeticWire.Triple R) :=
  Shape.via fun x => (x.a₁, x.b₁, x.c₁, x.a₂, x.b₂)

instance : Shape (ArithmeticWire.Noise R) :=
  Shape.via fun x => (x.a, x.b, x.d, x.e)

instance : Shape (ArithmeticWire.GateWire R) :=
  Shape.via fun x => (x.inputs, x.tripleAB, x.tripleC, x.sent, x.received, x.opened, x.out)

instance : Shape (ArithmeticWire.SelectorWire R) :=
  Shape.via fun x => (x.realProduct, x.dummyProduct, x.sentShare, x.peerShare)

instance : Shape (ArithmeticWire.DealerView R k b) :=
  Shape.via fun x => (x.tagTriples, x.appendTag, x.wordTriple, x.client)

instance : Shape (RSSWire.Edges R) :=
  Shape.via fun x => (x.e01, x.e12, x.e20)

instance : Shape (RSSWire.View R) :=
  Shape.via fun x => (x.input, x.previousMask, x.nextMask, x.sent, x.received)

instance : Shape (AppendixB.RssTape R) :=
  Shape.via fun x => (x.prev, x.next, x.incoming)

instance : Shape (TagSetup.DataView n m R) :=
  Shape.via fun x => (x.publicTags, x.requests)

instance {K : Type} [Shape K] : Shape (TagSetup.DealerView n m R K) :=
  Shape.via fun x => (x.dbKey, x.layout, x.publicTags, x.appended)

end

instance : Shape (AppendixB.DataSetup n m p w) :=
  Shape.via fun x => (x.localKeys, x.blocks, x.dbDummy, x.stashDummy)

instance : Shape (AppendixB.DataSlotCoins p k w) :=
  Shape.via fun x =>
    (x.query, x.stashTag, x.dbTag, x.tagRSS, x.rowRSS, x.tagGates, x.wordGate, x.responseMask)

instance : Shape (AppendixB.DealerSlotCoins p k w) :=
  Shape.via fun x => (x.tagRSS, x.rowRSS, x.tags, x.word, x.query, x.maskedReply)

instance : Shape (VectorDealer.SlotCoins w) :=
  Shape.via fun x => (x.row, x.helper, x.triple)

section
variable {T : Scheme (Tag p) (Tag p)} {W : Scheme (Tag p) (Word w)}

instance : Shape (AppendixB.DataSlot T W k) :=
  Shape.via fun x =>
    (x.query, x.stashTag, x.dbTag, x.queryRSS, x.rowRSS, x.lookup, x.dbSelector,
     x.stashSelector, x.output)

instance : Shape (AppendixB.DataCoins T W n m k) :=
  Shape.via fun x => (x.setup, x.slots, x.dpf)

instance : Shape (AppendixB.DealerCoins T W m k) :=
  Shape.via fun x => (x.slots, x.dpf)

instance : Shape (VectorEpoch.Slot T W k) :=
  Shape.via fun x => (x.row, x.scan, x.reply)

end

instance : Shape (RawEpoch.BaseSlot p k w) :=
  Shape.via fun x => (x.ownQuery, x.stashTag, x.dbTag, x.mask)

instance : Shape (RawEpoch.Base n m p k w) :=
  Shape.via fun x => (x.setup, x.slot)

instance {M : Protocol.Model} : Shape (Protocol.Shares M) :=
  Shape.via fun x => (x.key, x.blocks, x.dbDummy, x.pad, x.stash, x.db)

namespace EndToEnd
variable {x : Parameters}

instance {y : SecurityTheorem.Parameters} (r : Role) : Shape (SecurityTheorem.Tables y r) :=
  match r with
  | .data _ => inferInstanceAs (Shape (TagSetup.DataTape y.n y.m y.G))
  | .dealer => inferInstanceAs (Shape (TagSetup.DealerTape y.n y.m y.G y.D))

instance (r : Role) : Shape (Norm x r) :=
  match r with
  | .data _ => inferInstanceAs (Shape (PackedSeedBound.DataNorm x.tagDPF x.wordDPF x.n x.m x.k x.d))
  | .dealer => inferInstanceAs (Shape (PackedConcrete.DealerTape x.tagDPF x.wordDPF x.n x.m x.k x.d))

instance (r : Role) : Shape (View x r) :=
  match r with
  | .data _ => inferInstanceAs (Shape (PackedSecurity.DataView x.tagDPF x.wordDPF x.n x.m x.k x.d x.G))
  | .dealer => inferInstanceAs (Shape (PackedFrames.DealerView x.tagDPF x.wordDPF x.n x.m x.k x.d x.G x.D))

instance (r : Role) : Shape (StreamSpace x r) :=
  match r with
  | .data _ => inferInstanceAs (Shape (PackedSeeds.DataStream x.d x.m x.p x.w))
  | .dealer => inferInstanceAs (Shape (PackedSeeds.DealerStream x.d x.m x.p x.w))

end EndToEnd
end Shark
