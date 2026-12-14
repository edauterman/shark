import Shark.Sequential
import Shark.EndToEnd

/-! One refresh interval of the Appendix B protocol, written once for all
    parties.

    The model is the paper's hybrid model: a PRF evaluation is an ideal call
    that hands each data server a fresh additive share of the output, and
    every pair of parties has a private channel. Everything else is the
    protocol's own computation on the coins listed in `Keys`, `Seeds` and
    `Coins`, each of which belongs to one named party.

    `steps` runs the stash as a state machine: request `i` scans the rows
    that earlier requests appended, opens its two tags from its Beaver shares
    and reads the row found by looking the opened tag up in the public tag
    table. No step is told which block was requested or whether it was a
    repeat.

    `dataView` and `dealerView` are what one server holds at the end: its
    inputs, its coins and every message it sent or received, together with
    the complete view of each colluding client. They are read off the same
    execution. -/
namespace Shark.Protocol
open StashDPF (Scheme Tag Word Party RSS Row)
open ArithmeticWire (Pair Triple TagTriples own)

/-- What the protocol itself depends on: the label functions, the two point
    function schemes, the public blocks and the seed expansion. The model's
    `Parameters` adds the wire types of the primitive calls and fixes the
    corrupt party's two seeds, neither of which the protocol depends on. -/
structure Model extends SecurityTheorem.Parameters where
  d : Nat
  Seed : Type
  words : Fin d → Fin n → Word w
  expand : PackedSeeds.Expand d m p w Seed
  seedShape : Circuits.Shape Seed

instance (x : Model) : Circuits.Shape x.Seed := x.seedShape

variable (x : Model)

/-- The label keys and the shuffle. The shuffler samples `db` and `layout`.
    The two data servers jointly hold `stash` and `pad`. -/
structure Keys where
  db : x.D
  stash : x.K
  pad : x.P
  layout : Layout x.n x.m

/-- One seed per pair of servers. -/
structure Seeds where
  dealerOne : x.Seed
  oneTwo : x.Seed
  twoDealer : x.Seed

/-- The coins that are specific to one further word of the blocks. The
    shuffler samples all three: the first data server's share of each stored
    row, the value it uses to re-share its two stash-lookup outputs, and the
    Beaver triple for the output selection. -/
structure WordCoins where
  blockShare : Addr x.n x.m → Word x.w
  helper : Fin x.m → Word x.w
  triple : Fin x.m → Triple (Word x.w)

/-- The first data server's additive shares of the values that are shared
    at `Refresh` and by the ideal PRF calls. The second server's share of each
    value is the value minus this one.

    * `key`: shares of the three key values. The shuffler deals the database
      key's shares. Each data server samples its own share of the other two.
    * `blocks`, `dbDummy`: shares of the first word of every stored row and of
      every dummy database tag, dealt by the shuffler.
    * `pad`, `stash`, `db`: output shares of the ideal PRF calls. -/
structure Shares where
  key : Tag x.p × Tag x.p × Tag x.p
  blocks : Addr x.n x.m → Word x.w
  dbDummy : Fin x.m → Tag x.p
  pad : Fin x.m → Tag x.p
  stash : Fin x.m → Tag x.p
  db : Fin x.m → Tag x.p

/-- The remaining coins of the interval.

    * `queryShare`: the share of the index that client `i` sends to the first
      data server.
    * `rotation`: for each of the three stash-lookup instances, the two
      evaluators' masks and the generator's two key-generation seeds.
    * `tagTriples`: the shuffler's four Beaver triples for the two tag selections.
    * `helper`, `triple`: the shuffler's re-sharing value and Beaver triple for
      the first word of the blocks.
    * `extra`: the shuffler's coins for each further word. -/
structure Coins where
  shares : Shares x
  queryShare : Fin x.m → BitVec x.k
  rotation : Fin x.m → GetCorrect.RotationTape x.tagDPF x.wordDPF
  tagTriples : Fin x.m → TagTriples (Tag x.p)
  helper : Fin x.m → Word x.w
  triple : Fin x.m → Triple (Word x.w)
  extra : Fin x.d → WordCoins x

/-- An additive sharing between the data servers: the first server's share is
    the coin and the second server's share is the rest. -/
def share {R : Type} [Sub R] (value first : R) : Pair R := (first, value - first)

variable {x}

/-- Database tags as field elements, by logical address. -/
def dbTag (k : Keys x) (a : Addr x.n x.m) : Tag x.p := x.store.label (x.db k.db a)

/-- Stash tags of the real indices and padding tags of the slots. -/
def stashTag (k : Keys x) (a : Addr x.n x.m) : Tag x.p :=
  x.store.label (Tags.keyedTable x.stash x.pad (k.stash, k.pad) a)

/-- The tag column the shuffler sends to both data servers, in shuffled order. -/
def publicTags (k : Keys x) : Tags.Table x.n x.m x.G := TagSetup.physicalTable (x.db k.db) k.layout

/-- The same column as field elements. -/
def tagTable (k : Keys x) : Addr x.n x.m → Tag x.p := TagSetup.physicalTable (dbTag k) k.layout

/-- Pairwise masks for the replicated sharing of the stash tag. -/
def tagEdges (s : Seeds x) (i : Fin x.m) : RSSWire.Edges (Tag x.p) :=
  ⟨(x.expand.scalar .dealerOne s.dealerOne i).rssTag, (x.expand.scalar .oneTwo s.oneTwo i).rssTag,
    (x.expand.scalar .twoDealer s.twoDealer i).rssTag⟩

/-- One word of the blocks: its public contents, its coins, and its pairwise
    masks for the replicated sharing of the fetched row and for the reply. -/
structure Lane (x : Model) where
  database : Fin x.n → Word x.w
  coins : WordCoins x
  rowEdges : Fin x.m → RSSWire.Edges (Word x.w)
  replyMask : Fin x.m → Word x.w

def firstLane (s : Seeds x) (c : Coins x) : Lane x where
  database := x.store.database
  coins := ⟨c.shares.blocks, c.helper, c.triple⟩
  rowEdges i := ⟨(x.expand.scalar .dealerOne s.dealerOne i).rssBlock,
    (x.expand.scalar .oneTwo s.oneTwo i).rssBlock, (x.expand.scalar .twoDealer s.twoDealer i).rssBlock⟩
  replyMask i := (x.expand.scalar .oneTwo s.oneTwo i).reply

def extraLane (s : Seeds x) (c : Coins x) (j : Fin x.d) : Lane x where
  database := x.words j
  coins := c.extra j
  rowEdges i := ⟨(x.expand.extra .dealerOne s.dealerOne j i).1, (x.expand.extra .oneTwo s.oneTwo j i).1,
    (x.expand.extra .twoDealer s.twoDealer j i).1⟩
  replyMask i := (x.expand.extra .oneTwo s.oneTwo j i).2

section Run
variable (k : Keys x) (s : Seeds x) (c : Coins x) (q : Trace x.n x.m)

/-- The two data servers' shares of the row at a table position. A failed
    lookup reads nothing. -/
def fetched (L : Lane x) (pos : Option (Addr x.n x.m)) : Pair (Word x.w) :=
  share (pos.elim 0 (shuffledBlock k.layout L.database)) (pos.elim 0 L.coins.blockShare)

/-- The two data servers' shares of the stash tag of request `i`. -/
def stashPair (i : Fin x.m) : Pair (Tag x.p) := share (stashTag k (.inl (q i))) (c.shares.stash i)

/-- What request `i` feeds the stash state machine. -/
def inputs (L : Lane x) (i : Fin x.m) : Sequential.Inputs x.tagDPF x.wordDPF x.n x.m where
  query := RawEpoch.parts (stashPair k c q i) (tagEdges s i)
  dbTag := share (dbTag k (.inl (q i))) (c.shares.db i)
  dbDummy := share (dbTag k (.inr i)) (c.shares.dbDummy i)
  stashTag := stashPair k c q i
  stashDummy := share (stashTag k (.inr i)) (c.shares.pad i)
  triples := c.tagTriples i
  rotation := c.rotation i
  helper := L.coins.helper i
  fetch := fun pos => RawEpoch.parts (fetched k L pos) (L.rowEdges i)

/-- The interval, request by request. -/
def steps (L : Lane x) : Fin x.m → Sequential.Step x.n x.m x.p x.w :=
  Sequential.trace x.tagDPF x.wordDPF (tagTable k) (inputs k s c q L)

/-- The stash that request `i` scans. -/
def stash (L : Lane x) (i : Fin x.m) : List (Row x.p x.w) :=
  (GetCorrect.prior i).map fun j => (steps k s c q L j).row

/-- One party's view of the three stash-lookup instances of request `i`. -/
def scan (party : Party) (L : Lane x) (i : Fin x.m) : StashDPF.WireView x.tagDPF x.wordDPF :=
  let u := inputs k s c q L i
  let rows := stash k s c q L i
  StashDPF.real x.tagDPF x.wordDPF party u.query rows
    (GetCorrect.helperWords x.tagDPF x.wordDPF party u.query rows)
    (GetCorrect.partyCoins x.tagDPF x.wordDPF party u.rotation, u.helper)

/-- The data servers' shares of the hit flag in the tag ring. -/
def flagTag (i : Fin x.m) : Pair (Tag x.p) :=
  let a := (steps k s c q (firstLane s c) i).answers
  (a.1.flagTag, a.2.flagTag)

def flagWord (L : Lane x) (i : Fin x.m) : Pair (Word x.w) :=
  let a := (steps k s c q L i).answers
  (a.1.flagWord, a.2.flagWord)

def stashBlock (L : Lane x) (i : Fin x.m) : Pair (Word x.w) :=
  let a := (steps k s c q L i).answers
  (a.1.block, a.2.block)

/-- The row that request `i` read, as shares. -/
def readPair (L : Lane x) (i : Fin x.m) : Pair (Word x.w) :=
  fetched k L (steps k s c q L i).position

/-- The index shares that client `i` sends. -/
def queryPair (i : Fin x.m) : Pair (BitVec x.k) := share (x.store.encode (q i)) (c.queryShare i)

end Run

/-! ### What a data server holds -/
section Data
variable (value : Frames.KeyValues x.p) (side : Beaver.Side) (k : Keys x) (s : Seeds x)
  (c : Coins x) (q : Trace x.n x.m) (C : Fin x.m → Bool)

/-- Its key shares, its share of every stored row, and its shares of the
    dummy tags. -/
def dataSetup : AppendixB.DataSetup x.n x.m x.p x.w where
  localKeys := (own side (share value.db c.shares.key.1), own side (share value.stash c.shares.key.2.1),
    own side (share value.pad c.shares.key.2.2))
  blocks := fun a => own side (share (shuffledBlock k.layout x.store.database a) (c.shares.blocks a))
  dbDummy := fun i => own side (share (dbTag k (.inr i)) (c.shares.dbDummy i))
  stashDummy := fun i => own side (share (stashTag k (.inr i)) (c.shares.pad i))

/-- The output selection for one word of request `i`: the Beaver exchange,
    the server's query and reply shares, and the colluding client's view. -/
def dataReply (L : Lane x) (i : Fin x.m) :
    ArithmeticWire.GateWire (Word x.w) × ShareView x.k x.w :=
  ArithmeticWire.wordReal side (C i) (x.store.encode (q i)) (c.queryShare i)
    (flagWord k s c q L i) (stashBlock k s c q L i) (readPair k s c q L i) (L.replyMask i)
    (L.coins.triple i)

/-- Request `i` at a data server. -/
def dataSlot (i : Fin x.m) : AppendixB.DataSlot x.tagDPF x.wordDPF x.k :=
  let L := firstLane s c
  let u := inputs k s c q L i
  ⟨own side (queryPair c q i), own side u.stashTag, own side u.dbTag,
    RSSWire.real (RawEpoch.node side) u.stashTag (tagEdges s i),
    RSSWire.real (RawEpoch.node side) (readPair k s c q L i) (L.rowEdges i),
    scan k s c q (AppendixB.party side) L i,
    ArithmeticWire.selectorReal side (flagTag k s c q i) u.dbTag u.dbDummy u.triples.1,
    ArithmeticWire.selectorReal side (flagTag k s c q i) u.stashTag u.stashDummy u.triples.2,
    dataReply side k s c q C L i⟩

/-- A further word of the blocks at a data server. -/
def dataExtra (j : Fin x.d) :
    Tags.Table x.n x.m (Word x.w) × (Fin x.m → VectorEpoch.Slot x.tagDPF x.wordDPF x.k) :=
  let L := extraLane s c j
  (fun a => own side (share (shuffledBlock k.layout L.database a) (L.coins.blockShare a)),
   fun i => ⟨RSSWire.real (RawEpoch.node side) (readPair k s c q L i) (L.rowEdges i),
     scan k s c q (AppendixB.party side) L i, dataReply side k s c q C L i⟩)

/-- Everything a data server holds after the interval. -/
abbrev DataFull (x : Model) : Type :=
  (Tags.Table x.n x.m x.G × AppendixB.DataSetup x.n x.m x.p x.w ×
      (Fin x.m → AppendixB.DataSlot x.tagDPF x.wordDPF x.k)) ×
    (Fin x.d → Tags.Table x.n x.m (Word x.w) × (Fin x.m → VectorEpoch.Slot x.tagDPF x.wordDPF x.k))

def dataView : DataFull x :=
  ((publicTags k, dataSetup value side k c, dataSlot side k s c q C), dataExtra side k s c q C)

end Data

/-! ### What the shuffler holds -/
section Dealer
variable (k : Keys x) (s : Seeds x) (c : Coins x) (q : Trace x.n x.m) (C : Fin x.m → Bool)

/-- Request `i` at the shuffler: its two share-conversion exchanges, its view
    of the stash lookup, the triples it dealt, the append tag it is told, and
    the colluding client's view. -/
def dealerSlot (i : Fin x.m) : RSSWire.View (Tag x.p) × RSSWire.View (Word x.w) ×
    StashDPF.WireView x.tagDPF x.wordDPF × ArithmeticWire.DealerView (Tag x.p) x.k x.w :=
  let L := firstLane s c
  let u := inputs k s c q L i
  (RSSWire.real .dealer u.stashTag (tagEdges s i),
   RSSWire.real .dealer (readPair k s c q L i) (L.rowEdges i),
   scan k s c q .dealer L i,
   ArithmeticWire.dealerReal ⟨flagTag k s c q i, u.dbTag, u.dbDummy, u.stashTag, u.stashDummy⟩
     u.triples (C i) (x.store.encode (q i)) (c.queryShare i) (flagWord k s c q L i)
     (stashBlock k s c q L i) (readPair k s c q L i) (L.coins.triple i) (L.replyMask i))

/-- A further word of the blocks at the shuffler: both shares of every row
    it dealt, and per request the conversion, the lookup, its triple and the
    colluding client's view. -/
def dealerExtra (j : Fin x.d) : Tags.Table x.n x.m (Word x.w × Word x.w) ×
    (Fin x.m → RSSWire.View (Word x.w) × StashDPF.WireView x.tagDPF x.wordDPF ×
      Triple (Word x.w) × Option (ShareClientView x.k x.w)) :=
  let L := extraLane s c j
  (fun a => share (shuffledBlock k.layout L.database a) (L.coins.blockShare a),
   fun i =>
    let u := inputs k s c q L i
    let z := ArithmeticWire.dealerReal ⟨flagTag k s c q i, u.dbTag, u.dbDummy, u.stashTag, u.stashDummy⟩
      u.triples (C i) (x.store.encode (q i)) (c.queryShare i) (flagWord k s c q L i)
      (stashBlock k s c q L i) (readPair k s c q L i) (L.coins.triple i) (L.replyMask i)
    (RSSWire.real .dealer (readPair k s c q L i) (L.rowEdges i), scan k s c q .dealer L i,
      z.wordTriple, z.client))

/-- The shuffler's coins at `Refresh` for the tags and the first word: the
    first data server's share of the database key, of every stored row and of
    every dummy database tag. The shares it sends to the second data server
    are the public values minus these. -/
abbrev DealerSetup (x : Model) : Type :=
  Tag x.p × (Addr x.n x.m → Word x.w) × (Fin x.m → Tag x.p)

def dealerSetup : DealerSetup x := (c.shares.key.1, c.shares.blocks, c.shares.dbDummy)

/-- Everything the shuffler holds after the interval. -/
abbrev DealerFull (x : Model) : Type :=
  DealerSetup x ×
    ((x.D × Layout x.n x.m × (Fin x.m → RSSWire.View (Tag x.p) × RSSWire.View (Word x.w) ×
        StashDPF.WireView x.tagDPF x.wordDPF × ArithmeticWire.DealerView (Tag x.p) x.k x.w)) ×
      (Fin x.d → Tags.Table x.n x.m (Word x.w × Word x.w) ×
        (Fin x.m → RSSWire.View (Word x.w) × StashDPF.WireView x.tagDPF x.wordDPF ×
          Triple (Word x.w) × Option (ShareClientView x.k x.w))))

def dealerView : DealerFull x :=
  (dealerSetup c, ((k.db, k.layout, dealerSlot k s c q C), dealerExtra k s c q C))

end Dealer

end Shark.Protocol

/-- The protocol underlying a parameter set of the model. -/
@[reducible] def Shark.EndToEnd.Parameters.model (x : Shark.EndToEnd.Parameters) :
    Shark.Protocol.Model :=
  { x.toParameters with
    d := x.d, Seed := x.Seed, words := x.words, expand := x.expand,
    seedShape := x.seedShape }
