import Shark.Protocol
import Shark.GoodRun

/-! The modeled role views are projections of the one execution in
    `Protocol`.

    The security proof works with one run per corrupt role, each written in
    that role's own coordinates: a data server's own shares are its tape and
    the other server's shares are derived from them. Here each such run is
    shown to equal, on collision-free keys, the corresponding party's view of
    `Protocol.steps` under an explicit change of coordinates. -/
namespace Shark.Protocol
open StashDPF (Scheme Tag Word Party RSS Row)
open ArithmeticWire (Pair Triple TagTriples own)
open EndToEnd (Parameters Key Raw View goodCore keyBad)
open SecurityTheorem (Role)

variable {x : Parameters}

@[simp] theorem share_fst {R : Type} [Sub R] (v a : R) : (share v a).1 = a := rfl

theorem sharing_own {R : Type} [Lean.Grind.CommRing R] (side : Beaver.Side) (v a : R) :
    RawEpoch.sharing side v (own side (share v a)) = share v a := by
  cases side
  · rfl
  · simp only [RawEpoch.sharing, own, share, Prod.mk.injEq, and_true]; grind only

theorem sharing_elim {R : Type} [Lean.Grind.CommRing R] {A : Type} (side : Beaver.Side)
    (f g : A → R) (pos : Option A) :
    RawEpoch.sharing side (pos.elim 0 f) (pos.elim 0 fun a => own side (share (f a) (g a))) =
      share (pos.elim 0 f) (pos.elim 0 g) := by
  cases pos with
  | none =>
    cases side
    · rfl
    · simp only [Option.elim, RawEpoch.sharing, share, Prod.mk.injEq]; grind only
  | some a => exact sharing_own side (f a) (g a)

/-- The keys in a data server's order. -/
def dataKey (k : Keys x.model) : AppendixB.DataKeyTape x.n x.m x.D x.K x.P :=
  ((k.db, (k.stash, k.pad)), k.layout)

/-- The fixed context of one word in the data servers' model. -/
def laneFixed (k : Keys x.model) (q : Trace x.n x.m) (C : Fin x.m → Bool) (L : Lane x.model) :
    RawEpoch.Fixed x.n x.m x.k x.p x.w x.G :=
  ⟨{x.store with database := L.database}, TagSetup.dataKeys x.db x.stash x.pad (dataKey k), q, C⟩

section Data
variable (value : Frames.KeyValues x.p) (side : Beaver.Side) (k : Keys x.model) (s : Seeds x.model)
  (c : Coins x.model) (q : Trace x.n x.m) (C : Fin x.m → Bool)

/-- One word's tape in the coordinates of data server `side`: its own shares,
    all pairwise masks, and the shuffler's and the lookups' coins. -/
def laneTape (L : Lane x.model) : RawEpoch.Tape x.tagDPF x.wordDPF x.n x.m x.k :=
  let setup : AppendixB.DataSetup x.n x.m x.p x.w :=
    {dataSetup value side k c with
      blocks := fun a => own side (share (shuffledBlock k.layout L.database a) (L.coins.blockShare a))}
  let base : RawEpoch.Base x.n x.m x.p x.k x.w :=
    ⟨setup, fun i => ⟨own side (queryPair c q i), own side (stashPair k c q i),
      own side (share (dbTag k (.inl (q i))) (c.shares.db i)), L.replyMask i⟩⟩
  (((base, fun i => (tagEdges s i, L.rowEdges i)), fun i => (c.rotation i, L.coins.helper i)),
    fun i => (c.tagTriples i, L.coins.triple i))

theorem lane_seq (L : Lane x.model) :
    RawEpoch.seqInputs (laneFixed k q C L) x.tagDPF x.wordDPF side (laneTape value side k s c q L) =
      inputs k s c q L := by
  funext i
  simp only [RawEpoch.seqInputs, inputs, laneTape, laneFixed, RawEpoch.qparts, RawEpoch.queryPair,
    RawEpoch.wanted, dataSetup, stashPair, fetched, sharing_own, sharing_elim, dataKey,
    TagSetup.dataKeys, stashTag, dbTag]

end Data

section DataAgreement
variable (value : Frames.KeyValues x.p) (side : Beaver.Side) (k : Keys x.model) (s : Seeds x.model)
  (c : Coins x.model) (q : Trace x.n x.m) (C : Fin x.m → Bool)

theorem good_injective (good : BlockStore.dataBad x.db x.stash x.pad (dataKey k) = false) :
    Function.Injective (x.db k.db) ∧
      Function.Injective (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) := by
  have two := Bool.or_eq_false_iff.mp good
  exact ⟨TagSetup.injective_of_no_collision _ two.1, TagSetup.injective_of_no_collision _ two.2⟩

/-- On collision-free keys the modeled run of one word reads the stash rows,
    the table position and the lookup answers of the state machine. -/
theorem lane_steps (good : BlockStore.dataBad x.db x.stash x.pad (dataKey k) = false)
    (L : Lane x.model) (i : Fin x.m) :
    (steps k s c q L i).row =
        RawEpoch.rparts (laneFixed k q C L) side (laneTape value side k s c q L).1.1 i ∧
    (steps k s c q L i).position = ((RawEpoch.tags (laneFixed k q C L)).requests i).2.1 ∧
    (steps k s c q L i).answers = RawEpoch.answers (laneFixed k q C L) x.tagDPF x.wordDPF side
        (laneTape value side k s c q L).1.1 i ((laneTape value side k s c q L).1.2 i) := by
  obtain ⟨di, si⟩ := good_injective k good
  have h := RawEpoch.sequential (laneFixed k q C L) x.tagDPF x.wordDPF di si side
    (laneTape value side k s c q L) i
  rw [lane_seq] at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

theorem lane_payload (good : BlockStore.dataBad x.db x.stash x.pad (dataKey k) = false)
    (L : Lane x.model) (i : Fin x.m) :
    RawEpoch.payloadPair (laneFixed k q C L) side (laneTape value side k s c q L).1.1.1 i =
      readPair k s c q L i := by
  have h := (lane_steps value side k s c q C good L i).2.1
  simp only [RawEpoch.payloadPair, RawEpoch.stored, RawEpoch.ownWord, ← h, readPair, fetched]
  exact sharing_elim side _ _ _

theorem lane_scan (good : BlockStore.dataBad x.db x.stash x.pad (dataKey k) = false)
    (L : Lane x.model) (i : Fin x.m) :
    RawEpoch.scan (laneFixed k q C L) x.tagDPF x.wordDPF side (laneTape value side k s c q L).1.1 i
        ((laneTape value side k s c q L).1.2 i) = scan k s c q (AppendixB.party side) L i := by
  have rows : RawEpoch.prevRows (laneFixed k q C L) side (laneTape value side k s c q L).1.1 i =
      stash k s c q L i := by
    simp only [RawEpoch.prevRows, AppendixB.earlier, stash]
    exact List.map_congr_left fun j _ => ((lane_steps value side k s c q C good L j).1).symm
  have query : RawEpoch.qparts (laneFixed k q C L) side (laneTape value side k s c q L).1.1 i =
      (inputs k s c q L i).query :=
    congrArg Sequential.Inputs.query (congrFun (lane_seq value side k s c q C L) i)
  simp only [RawEpoch.scan, scan, rows, query]
  rfl

/-- The inputs of the modeled Beaver arithmetic are the execution's values. -/
theorem lane_inputs (good : BlockStore.dataBad x.db x.stash x.pad (dataKey k) = false)
    (L : Lane x.model) (i : Fin x.m) :
    RawEpoch.inputs (laneFixed k q C L) x.tagDPF x.wordDPF side (laneTape value side k s c q L).1.1 i
        ((laneTape value side k s c q L).1.2 i) =
      { tags := ⟨((steps k s c q L i).answers.1.flagTag, (steps k s c q L i).answers.2.flagTag),
          (inputs k s c q L i).dbTag, (inputs k s c q L i).dbDummy, (inputs k s c q L i).stashTag,
          (inputs k s c q L i).stashDummy⟩
        flagWord := flagWord k s c q L i
        stashBlock := stashBlock k s c q L i
        dbBlock := readPair k s c q L i
        corrupt := C i
        index := x.store.encode (q i)
        query := c.queryShare i
        mask := L.replyMask i } := by
  have a := (lane_steps value side k s c q C good L i).2.2
  have pay := lane_payload value side k s c q C good L i
  simp only [RawEpoch.inputs, ← a, pay, flagWord, stashBlock]
  simp only [laneTape, laneFixed, inputs, RawEpoch.queryPair, RawEpoch.wanted, dataSetup, stashPair,
    queryPair, sharing_own, dataKey, TagSetup.dataKeys, stashTag, dbTag, share_fst]

/-- A data server's tape in the model: its own shares, the masks from all
    three seeds, and the remaining coins. -/
def dataTape : Raw x (.data side) :=
  (laneTape value side k s c q (firstLane s c), fun j =>
    let E := extraLane s c j
    ((((fun a => own side (share (shuffledBlock k.layout E.database a) (E.coins.blockShare a)),
        E.replyMask), E.rowEdges), E.coins.helper), E.coins.triple))

/-- Drop the model's bookkeeping of which logical tag each request opened.
    A data server sees the opened values themselves, in its selector exchange. -/
def forgetData (v : View x (.data side)) : DataFull x.model := ((v.1.1.publicTags, v.1.2.1, v.1.2.2), v.2)

/-- On collision-free keys, the modeled run of a data server is that
    server's view of the execution. -/
theorem data_agrees (good : BlockStore.dataBad x.db x.stash x.pad (dataKey k) = false) :
    forgetData side (goodCore x (.data side) () q C (dataKey k) (dataTape value side k s c q)) =
      dataView value side k s c q C := by
  have slot (L : Lane x.model) (i : Fin x.m) := lane_inputs value side k s c q C good L i
  have scans (L : Lane x.model) (i : Fin x.m) := lane_scan value side k s c q C good L i
  have pays (L : Lane x.model) (i : Fin x.m) := lane_payload value side k s c q C good L i
  apply Prod.ext
  · apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    funext i
    have h := slot (firstLane s c) i
    have hs := scans (firstLane s c) i
    have hp := pays (firstLane s c) i
    change (RawEpoch.raw (laneFixed k q C (firstLane s c)) x.tagDPF x.wordDPF side
      (laneTape value side k s c q (firstLane s c))).2.2 i = dataSlot side k s c q C i
    simp only [RawEpoch.raw, RawSlot.dataReal, h, hs, hp]
    simp only [dataSlot, dataReply, laneTape, laneFixed, inputs, RawEpoch.queryPair, RawEpoch.wanted,
      stashPair, sharing_own, dataKey, TagSetup.dataKeys, stashTag, dbTag, flagTag, queryPair]
  · funext j
    have word : VectorEpoch.rawWord x.tagDPF x.wordDPF (laneFixed k q C (firstLane s c)) (x.words j)
        side (laneTape value side k s c q (firstLane s c)) ((dataTape value side k s c q).2 j) =
        ((fun a => own side (share (shuffledBlock k.layout (extraLane s c j).database a)
            ((extraLane s c j).coins.blockShare a))),
         fun i =>
          let g := laneFixed k q C (extraLane s c j)
          let t := laneTape value side k s c q (extraLane s c j)
          let X := RawEpoch.inputs g x.tagDPF x.wordDPF side t.1.1 i (t.1.2 i)
          ⟨RSSWire.real (RawEpoch.node side) (RawEpoch.payloadPair g side t.1.1.1 i) (t.1.1.2 i).2,
            RawEpoch.scan g x.tagDPF x.wordDPF side t.1.1 i (t.1.2 i),
            ArithmeticWire.wordReal side X.corrupt X.index X.query X.flagWord X.stashBlock X.dbBlock
              X.mask (t.2 i).2⟩) := rfl
    change VectorEpoch.rawWord x.tagDPF x.wordDPF (laneFixed k q C (firstLane s c)) (x.words j)
        side (laneTape value side k s c q (firstLane s c)) ((dataTape value side k s c q).2 j) =
      dataExtra side k s c q C j
    rw [word]
    simp only [slot, scans, pays, dataExtra, dataReply]
    rfl

end DataAgreement

/-! ### The shuffler -/
section DealerAgreement
variable (k : Keys x.model) (s : Seeds x.model) (c : Coins x.model) (q : Trace x.n x.m) (C : Fin x.m → Bool)

/-- The keys in the shuffler's order. -/
def dealerKey (k : Keys x.model) : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P :=
  ((k.db, k.layout), (k.stash, k.pad))

/-- The first data server's shares, which the shuffler's model takes as
    given: the ones it dealt and the ideal calls' output shares. -/
def laneSplits (L : Lane x.model) : DealerEpoch.Splits x.n x.m x.p x.w where
  dbBlocks := L.coins.blockShare
  dbTag := c.shares.db
  stashTag := c.shares.stash
  dbDummy := c.shares.dbDummy
  stashDummy := c.shares.pad

/-- An edge triple in the shuffler's coordinates. -/
def dealerEdges {R : Type} (e : RSSWire.Edges R) : AppendixB.RssTape R := ⟨e.e20, e.e01, e.e12⟩

/-- One word's tape in the shuffler's coordinates. -/
def dealerLane (L : Lane x.model) : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k where
  slots i := ⟨dealerEdges (tagEdges s i), dealerEdges (L.rowEdges i), c.tagTriples i,
    L.coins.triple i, c.queryShare i, L.replyMask i⟩
  dpf i := (GetCorrect.partyCoins x.tagDPF x.wordDPF .dealer (c.rotation i), L.coins.helper i)

theorem dealer_seq (L : Lane x.model) :
    DealerEpoch.seqInputs x.tagDPF x.wordDPF {x.store with database := L.database} (x.db k.db)
        (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q (laneSplits c L)
        (dealerLane s c L) = inputs k s c q L := by
  funext i
  have rot := (GetCorrect.partyCoinIso x.tagDPF x.wordDPF .dealer).left_inv (c.rotation i)
  simp only [GetCorrect.partyCoinIso] at rot
  simp only [DealerEpoch.seqInputs, inputs, dealerLane, laneSplits, rot]
  rfl

theorem dealer_injective (good : BlockStore.dealerBad x.db x.stash x.pad (dealerKey k) = false) :
    Function.Injective (x.db k.db) ∧
      Function.Injective (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) := by
  have two := Bool.or_eq_false_iff.mp good
  exact ⟨TagSetup.injective_of_no_collision _ two.1, TagSetup.injective_of_no_collision _ two.2⟩

/-- On collision-free keys the shuffler's modeled run of one word reads the
    table position, the stash rows and the lookup answers of the state machine. -/
theorem dealer_steps (good : BlockStore.dealerBad x.db x.stash x.pad (dealerKey k) = false)
    (L : Lane x.model) (i : Fin x.m) :
    (steps k s c q L i).position = some (k.layout.toFun (accessed q i)) ∧
    stash k s c q L i = DealerEpoch.rows {x.store with database := L.database}
        (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q (laneSplits c L)
        (dealerLane s c L).slots i ∧
    (steps k s c q L i).answers = DealerEpoch.answers x.tagDPF x.wordDPF
        {x.store with database := L.database} (Tags.keyedTable x.stash x.pad (k.stash, k.pad))
        k.layout q (laneSplits c L) (dealerLane s c L).slots i ((dealerLane s c L).dpf i) := by
  obtain ⟨di, si⟩ := dealer_injective k good
  have h := DealerEpoch.sequential x.tagDPF x.wordDPF {x.store with database := L.database}
    (x.db k.db) (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q (laneSplits c L) di si
    (dealerLane s c L) i
  rw [dealer_seq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- The shuffler's modeled view of request `i` for one word. -/
theorem dealer_slot (good : BlockStore.dealerBad x.db x.stash x.pad (dealerKey k) = false)
    (L : Lane x.model) (i : Fin x.m) :
    (DealerEpoch.run x.tagDPF x.wordDPF {x.store with database := L.database} (x.db k.db)
        (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q (laneSplits c L) k.db C
        (dealerLane s c L)).2 i =
      (RSSWire.real .dealer (stashPair k c q i) (tagEdges s i),
       RSSWire.real .dealer (readPair k s c q L i) (L.rowEdges i),
       scan k s c q .dealer L i,
       ArithmeticWire.dealerReal
         ⟨((steps k s c q L i).answers.1.flagTag, (steps k s c q L i).answers.2.flagTag),
           (inputs k s c q L i).dbTag, (inputs k s c q L i).dbDummy, (inputs k s c q L i).stashTag,
           (inputs k s c q L i).stashDummy⟩
         (c.tagTriples i) (C i) (x.store.encode (q i)) (c.queryShare i) (flagWord k s c q L i)
         (stashBlock k s c q L i) (readPair k s c q L i) (L.coins.triple i) (L.replyMask i)) := by
  obtain ⟨pos, rows, ans⟩ := dealer_steps k s c q good L i
  have query : DealerEpoch.queries {x.store with database := L.database}
      (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) q (laneSplits c L) (dealerLane s c L).slots i =
      (inputs k s c q L i).query :=
    congrArg Sequential.Inputs.query (congrFun (dealer_seq k s c q L) i)
  simp only [DealerEpoch.run, Id.run, DealerEpoch.rawDPF, ← ans, ← rows, query, scan, readPair, pos,
    flagWord, stashBlock]
  rfl

/-- The shuffler's tape in the model. -/
def dealerTape : Raw x .dealer :=
  (dealerLane s c (firstLane s c), fun j =>
    let E := extraLane s c j
    ((E.coins.blockShare, fun i => ⟨dealerEdges (E.rowEdges i), E.coins.helper i, E.coins.triple i⟩),
      E.replyMask))

/-- Drop the model's bookkeeping of which logical stash tag each request
    appended. The shuffler is told the appended values themselves. -/
def forgetDealer (v : View x .dealer) :
    (x.D × Layout x.n x.m × (Fin x.m → RSSWire.View (Tag x.p) × RSSWire.View (Word x.w) ×
        StashDPF.WireView x.tagDPF x.wordDPF × ArithmeticWire.DealerView (Tag x.p) x.k x.w)) ×
      (Fin x.d → Tags.Table x.n x.m (Word x.w × Word x.w) ×
        (Fin x.m → RSSWire.View (Word x.w) × StashDPF.WireView x.tagDPF x.wordDPF ×
          Triple (Word x.w) × Option (ShareClientView x.k x.w))) :=
  ((v.1.1.dbKey, v.1.1.layout, v.1.2), v.2)

/-- On collision-free keys, the modeled run of the shuffler is the shuffler's
    view of the execution, once the shares the model takes as given are the
    execution's. -/
theorem dealer_agrees (good : BlockStore.dealerBad x.db x.stash x.pad (dealerKey k) = false)
    (splits : EndToEnd.SplitInput x .dealer)
    (given : splits (dealerKey k) = laneSplits c (firstLane s c)) :
    forgetDealer (goodCore x .dealer splits q C (dealerKey k) (dealerTape s c)) =
      (dealerView k s c q C).2 := by
  have slot (L : Lane x.model) (i : Fin x.m) := dealer_slot k s c q C good L i
  apply Prod.ext
  · apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    funext i
    change (DealerEpoch.run x.tagDPF x.wordDPF {x.store with database := (firstLane s c).database}
      (x.db k.db) (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q
      (splits (dealerKey k)) k.db C (dealerLane s c (firstLane s c))).2 i = dealerSlot k s c q C i
    rw [given, slot]
    rfl
  · funext j
    change VectorDealer.rawWord x.tagDPF x.wordDPF x.store (x.db k.db)
      (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q (splits (dealerKey k)) k.db C
      (x.words j) (dealerLane s c (firstLane s c)) ((dealerTape s c).2 j) = dealerExtra k s c q C j
    rw [given]
    have word : VectorDealer.rawWord x.tagDPF x.wordDPF x.store (x.db k.db)
        (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q (laneSplits c (firstLane s c))
        k.db C (x.words j) (dealerLane s c (firstLane s c)) ((dealerTape s c).2 j) =
        ((fun a => share (shuffledBlock k.layout (extraLane s c j).database a)
            ((extraLane s c j).coins.blockShare a)),
         fun i =>
          let z := (DealerEpoch.run x.tagDPF x.wordDPF
            {x.store with database := (extraLane s c j).database} (x.db k.db)
            (Tags.keyedTable x.stash x.pad (k.stash, k.pad)) k.layout q
            (laneSplits c (extraLane s c j)) k.db C (dealerLane s c (extraLane s c j))).2 i
          (z.2.1, z.2.2.1, z.2.2.2.wordTriple, z.2.2.2.client)) := rfl
    rw [word]
    simp only [slot, dealerExtra]
    rfl

end DealerAgreement

end Shark.Protocol
