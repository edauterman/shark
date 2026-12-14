import Shark.Agreement
import Shark.Hybrid
import Shark.Uniform
import Shark.Circuits
import Shark.ProtocolShapes

/-! The view experiment of Appendix A for the execution in `Protocol`.

    `actual` is the joint law of the corrupt server's view and the colluding
    clients' views when the keys, the three seeds and all coins are uniform.
    The rest of the file relates it to the model's game for that role, where
    the corrupt server's two seeds are fixed and its tape is written in its
    own coordinates. -/
namespace Shark.Protocol
open StashDPF (Tag Word)
open ArithmeticWire (Pair Triple TagTriples own)
open EndToEnd
open SecurityTheorem (Role)
open PrimitiveCalls (Law)
open ConcreteSecurity (bit)
open Channels (Known)

/-- The model's parameters for a protocol in the hybrid model: no wire
    carries information, and the corrupt party's two seeds are `known`. -/
@[reducible] def Model.params (M : Model) (known : Known M.Seed) : Parameters :=
  { M.toParameters with
    d := M.d, Seed := M.Seed, Header := Unit, GoldWire := Unit, PacketWire := Unit, Coin := Unit,
    words := M.words, expand := M.expand, known := known, headers := fun _ _ => (),
    seedShape := M.seedShape, headerShape := inferInstance, goldWireShape := inferInstance,
    packetWireShape := inferInstance, coinShape := inferInstance }

variable {M : Model}

/-- The coins other than the first data server's shares. -/
structure Rest (M : Model) where
  queryShare : Fin M.m → BitVec M.k
  rotation : Fin M.m → GetCorrect.RotationTape M.tagDPF M.wordDPF
  tagTriples : Fin M.m → TagTriples (Tag M.p)
  helper : Fin M.m → Word M.w
  triple : Fin M.m → Triple (Word M.w)
  extra : Fin M.d → WordCoins M

def join (sh : Shares M) (r : Rest M) : Coins M :=
  ⟨sh, r.queryShare, r.rotation, r.tagTriples, r.helper, r.triple, r.extra⟩

/-- How each key is represented in the field in which it is shared, and how
    the ideal PRF functionality decodes a reconstructed value back to a key.
    Decoding inverts the representation, so the functionality evaluates the
    label function of exactly the key whose shares it is given. -/
structure KeyValue (M : Model) where
  db : M.D → Tag M.p
  stash : M.K → Tag M.p
  pad : M.P → Tag M.p
  dbKey : Tag M.p → M.D
  stashKey : Tag M.p → M.K
  padKey : Tag M.p → M.P
  db_key : ∀ d, dbKey (db d) = d
  stash_key : ∀ k, stashKey (stash k) = k
  pad_key : ∀ k, padKey (pad k) = k

def KeyValue.at (kv : KeyValue M) (k : Keys M) : Frames.KeyValues M.p :=
  ⟨kv.db k.db, kv.stash k.stash, kv.pad k.pad⟩

/-- The ideal PRF calls use the shared keys: decoding the sum of the two data
    servers' key shares gives the keys whose label functions the execution
    evaluates (`dbTag`, `stashTag`). -/
theorem shared_keys (kv : KeyValue M) (k : Keys M) (c : Coins M) :
    let one := (dataSetup (kv.at k) .first k c).localKeys
    let two := (dataSetup (kv.at k) .second k c).localKeys
    kv.dbKey (one.1 + two.1) = k.db ∧ kv.stashKey (one.2.1 + two.2.1) = k.stash ∧
      kv.padKey (one.2.2 + two.2.2) = k.pad := by
  have sum (v a : Tag M.p) : own .first (share v a) + own .second (share v a) = v := by
    simp only [own, share]; grind only
  simp only [dataSetup, sum, KeyValue.at, kv.db_key, kv.stash_key, kv.pad_key, and_self]

/-- When a key's representation is a bijection onto the share ring, drawing
    the key and the first share uniformly is the same as drawing the two
    shares independently and uniformly. This is how the two data servers
    sample their shares of the stash and padding keys. -/
theorem independent_shares {K : Type} {p : Nat} (keys : NonemptyEnumeration K)
    (ring : NonemptyEnumeration (Tag p)) (value : K → Tag p) (key : Tag p → K)
    (left : ∀ k, key (value k) = k) (right : ∀ t, value (key t) = t)
    (F : Tag p × Tag p → Rat) :
    ((Law.uniform keys).mean fun k => (Law.uniform ring).mean fun a => F (a, value k - a)) =
      (Law.uniform ring).mean fun a => (Law.uniform ring).mean fun b => F (a, b) := by
  have first := Uniform.mean_iso keys ring ⟨value, key, left, right⟩
    (fun t => (Law.uniform ring).mean fun a => F (a, t - a))
  refine Eq.trans first ?_
  rw [ConcreteSecurity.mean_swap]
  apply congrArg
  funext a
  exact Uniform.mean_iso ring ring
    ⟨fun t => t - a, fun b => b + a, fun t => by grind only, fun b => by grind only⟩
    (fun b => F (a, b))

/-- The sample spaces of the execution. Every draw is uniform. -/
structure Sampling (M : Model) where
  keys : NonemptyEnumeration (Keys M)
  seeds : NonemptyEnumeration M.Seed
  shares : NonemptyEnumeration (Shares M)
  rest : NonemptyEnumeration (Rest M)

/-- A server's two seeds, in the order (previous, next) around the ring
    shuffler, first data server, second data server. -/
def incident : Role → Seeds M → Known M.Seed
  | .data .first, s => ⟨s.dealerOne, s.oneTwo⟩
  | .data .second, s => ⟨s.oneTwo, s.twoDealer⟩
  | .dealer, s => ⟨s.twoDealer, s.dealerOne⟩

/-- The three seeds, named from one server's two and the third. -/
def seedsOf : Role → Known M.Seed → M.Seed → Seeds M
  | .data .first, ks, z => ⟨ks.prev, ks.next, z⟩
  | .data .second, ks, z => ⟨z, ks.prev, ks.next⟩
  | .dealer, ks, z => ⟨ks.next, z, ks.prev⟩

theorem incident_seedsOf (r : Role) (ks : Known M.Seed) (z : M.Seed) :
    incident r (seedsOf r ks z) = ks := by
  cases r with
  | data side => cases side <;> rfl
  | dealer => rfl

/-- Everything one server holds after the interval, besides its two seeds. -/
abbrev Full (M : Model) : Role → Type
  | .data _ => DataFull M
  | .dealer => DealerFull M

instance (r : Role) : Circuits.Shape (Full M r) :=
  match r with
  | .data _ => inferInstanceAs (Circuits.Shape (DataFull M))
  | .dealer => inferInstanceAs (Circuits.Shape (DealerFull M))

/-- The corrupt server's view: its two seeds and everything else it holds,
    including the views of the colluding clients. -/
def view (kv : KeyValue M) : (r : Role) → Keys M → Seeds M → Coins M → Trace M.n M.m →
    (Fin M.m → Bool) → Known M.Seed × Full M r
  | .data side, k, s, c, q, C => (incident (.data side) s, dataView (kv.at k) side k s c q C)
  | .dealer, k, s, c, q, C => (incident .dealer s, dealerView k s c q C)

/-- The view experiment. The three seeds are independent and uniform; they
    are drawn as the corrupt server's two seeds and then the third. -/
def actual (sp : Sampling M) (kv : KeyValue M) (r : Role) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) : Law (Known M.Seed × Full M r) :=
  ((Law.uniform sp.seeds).pair ((Law.uniform sp.seeds).pair ((Law.uniform sp.seeds).pair
    ((Law.uniform sp.keys).pair ((Law.uniform sp.shares).pair (Law.uniform sp.rest)))))).map
    fun u => view kv r u.2.2.2.1 (seedsOf r ⟨u.1, u.2.1⟩ u.2.2.1) (join u.2.2.2.2.1 u.2.2.2.2.2) q C

/-- The experiment with the corrupt server's two seeds fixed. -/
def actualAt (sp : Sampling M) (kv : KeyValue M) (r : Role) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) (ks : Known M.Seed) (f : Known M.Seed × Full M r → Rat) : Rat :=
  (Law.uniform sp.seeds).mean fun z => (Law.uniform sp.keys).mean fun k =>
    (Law.uniform sp.shares).mean fun sh => (Law.uniform sp.rest).mean fun rest =>
      f (view kv r k (seedsOf r ks z) (join sh rest) q C)

theorem actual_mean (sp : Sampling M) (kv : KeyValue M) (r : Role) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) (f : Known M.Seed × Full M r → Rat) :
    (actual sp kv r q C).mean f =
      (Law.uniform sp.seeds).mean fun prev => (Law.uniform sp.seeds).mean fun next =>
        actualAt sp kv r q C ⟨prev, next⟩ f := by
  simp only [actual, actualAt, PrimitiveBoundary.mean_map, PrimitiveBoundary.mean_pair]

/-! ### A data server's tape -/
section DataTape
variable {x : Parameters}

/-- The pairwise masks of an interval. In the model they are coordinates of
    the tape that the seeds' expansions overwrite. -/
abbrev Junk (M : Model) : Type :=
  (Fin M.m → (RSSWire.Edges (Tag M.p) × RSSWire.Edges (Word M.w)) × Word M.w) ×
    (Fin M.d → (Fin M.m → RSSWire.Edges (Word M.w)) × (Fin M.m → Word M.w))

/-- The masks that the three seeds expand to. -/
def seedJunk (s : Seeds M) : Junk M :=
  (fun i => ((tagEdges s i,
      ⟨(M.expand.scalar .dealerOne s.dealerOne i).rssBlock, (M.expand.scalar .oneTwo s.oneTwo i).rssBlock,
        (M.expand.scalar .twoDealer s.twoDealer i).rssBlock⟩),
      (M.expand.scalar .oneTwo s.oneTwo i).reply),
   fun w => (fun i => ⟨(M.expand.extra .dealerOne s.dealerOne w i).1,
      (M.expand.extra .oneTwo s.oneTwo w i).1, (M.expand.extra .twoDealer s.twoDealer w i).1⟩,
     fun i => (M.expand.extra .oneTwo s.oneTwo w i).2))

/-- A data server's tape from its own shares, the other coins and the masks. -/
def ownTape (side : Beaver.Side) (c : Coins x.model) (j : Junk x.model) : Raw x (.data side) :=
  let base : RawEpoch.Base x.n x.m x.p x.k x.w :=
    ⟨⟨c.shares.key, c.shares.blocks, c.shares.dbDummy, c.shares.pad⟩,
      fun i => ⟨c.queryShare i, c.shares.stash i, c.shares.db i, (j.1 i).2⟩⟩
  ((((base, fun i => (j.1 i).1), fun i => (c.rotation i, c.helper i)),
      fun i => (c.tagTriples i, c.triple i)),
    fun w => (((((c.extra w).blockShare, (j.2 w).2), (j.2 w).1), (c.extra w).helper),
      (c.extra w).triple))

/-- Every tape of a data server arises this way, exactly once. -/
def ownIso (side : Beaver.Side) : Iso (Coins x.model × Junk x.model) (Raw x (.data side)) where
  toFun u := ownTape side u.1 u.2
  invFun t :=
    (⟨⟨t.1.1.1.1.setup.localKeys, t.1.1.1.1.setup.blocks, t.1.1.1.1.setup.dbDummy,
        t.1.1.1.1.setup.stashDummy, fun i => (t.1.1.1.1.slot i).stashTag,
        fun i => (t.1.1.1.1.slot i).dbTag⟩,
      fun i => (t.1.1.1.1.slot i).ownQuery, fun i => (t.1.1.2 i).1, fun i => (t.1.2 i).1,
      fun i => (t.1.1.2 i).2, fun i => (t.1.2 i).2,
      fun w => ⟨(t.2 w).1.1.1.1, (t.2 w).1.2, (t.2 w).2⟩⟩,
     (fun i => (t.1.1.1.2 i, (t.1.1.1.1.slot i).mask),
      fun w => ((t.2 w).1.1.2, (t.2 w).1.1.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Writing the expansions of the server's two seeds and of the third seed
    onto a tape replaces exactly its masks. -/
theorem pinned_own (side : Beaver.Side) (c : Coins x.model) (j : Junk x.model) (z : x.Seed) :
    pinned x (.data side) ((opposite x (.data side)).put (ownTape side c j)
        (expanded x (.data side) z)) =
      ownTape side c (seedJunk (seedsOf (.data side) x.known z)) := by
  cases side <;> rfl

theorem own_twice {R : Type} [Lean.Grind.CommRing R] (side : Beaver.Side) (v a : R) :
    own side (share v (own side (share v a))) = a := by
  cases side
  · rfl
  · simp only [own, share]; grind only

/-- The coins in the coordinates of data server `side`: every share of the
    first server is replaced by that server's own share of the same value. -/
def ownShares (value : Frames.KeyValues x.p) (side : Beaver.Side) (k : Keys x.model)
    (q : Trace x.n x.m) (c : Coins x.model) : Coins x.model :=
  { c with
    shares := ⟨(own side (share value.db c.shares.key.1), own side (share value.stash c.shares.key.2.1),
        own side (share value.pad c.shares.key.2.2)),
      fun a => own side (share (shuffledBlock k.layout x.store.database a) (c.shares.blocks a)),
      fun i => own side (share (dbTag k (.inr i)) (c.shares.dbDummy i)),
      fun i => own side (share (stashTag k (.inr i)) (c.shares.pad i)),
      fun i => own side (stashPair k c q i),
      fun i => own side (share (dbTag k (.inl (q i))) (c.shares.db i))⟩
    queryShare := fun i => own side (queryPair c q i)
    extra := fun w => {c.extra w with
      blockShare := fun a => own side (share (shuffledBlock k.layout (x.words w) a)
        ((c.extra w).blockShare a))} }

theorem ownShares_twice (value : Frames.KeyValues x.p) (side : Beaver.Side) (k : Keys x.model)
    (q : Trace x.n x.m) (c : Coins x.model) :
    ownShares value side k q (ownShares value side k q c) = c := by
  cases side
  · rfl
  · rcases c with ⟨⟨⟨k1, k2, k3⟩, blocks, dbDummy, pad, stash, db⟩, query, rot, tt, helper, triple, extra⟩
    simp only [ownShares, stashPair, queryPair, own_twice]

/-- Changing to a data server's coordinates permutes the coins. -/
def ownSharesIso (value : Frames.KeyValues x.p) (side : Beaver.Side) (k : Keys x.model)
    (q : Trace x.n x.m) : Iso (Coins x.model) (Coins x.model) :=
  ⟨ownShares value side k q, ownShares value side k q, ownShares_twice value side k q,
    ownShares_twice value side k q⟩

/-- The tape that `Agreement` assigns to an execution is the tape of the
    coins in the server's coordinates with the seeds' masks. -/
theorem dataTape_own (value : Frames.KeyValues x.p) (side : Beaver.Side) (k : Keys x.model)
    (s : Seeds x.model) (c : Coins x.model) (q : Trace x.n x.m) :
    dataTape value side k s c q = ownTape side (ownShares value side k q c) (seedJunk s) := rfl

end DataTape

/-! ### Sample spaces shared by the roles -/
section Spaces

def coinsIso : Iso (Shares M × Rest M) (Coins M) :=
  ⟨fun u => join u.1 u.2,
    fun c => (c.shares, ⟨c.queryShare, c.rotation, c.tagTriples, c.helper, c.triple, c.extra⟩),
    fun _ => rfl, fun _ => rfl⟩

/-- All coins: the first server's shares and the rest, independently. -/
def coinsEnum (sp : Sampling M) : NonemptyEnumeration (Coins M) :=
  PackedSecurity.enumerate (Uniform.prod sp.shares sp.rest) coinsIso

theorem coins_mean (sp : Sampling M) (F : Coins M → Rat) :
    (Law.uniform (coinsEnum sp)).mean F =
      (Law.uniform sp.shares).mean fun sh => (Law.uniform sp.rest).mean fun r => F (join sh r) := by
  rw [coinsEnum, Uniform.mean_enumerate, Uniform.mean_prod]
  rfl

def unitIso (A : Type) : Iso A (A × Unit) := ⟨fun a => (a, ()), fun u => u.1, fun _ => rfl, fun _ => rfl⟩

private def edgesCover {R : Type} (c : TapeCover R) : TapeCover (RSSWire.Edges R) :=
  (c.prod (c.prod c)).mapOnto (fun t => ⟨t.1, t.2.1, t.2.2⟩) (fun e => ⟨(e.e01, e.e12, e.e20), rfl⟩)

/-- All values of the mask coordinates. -/
noncomputable def junkEnum (M : Model) : NonemptyEnumeration (Junk M) :=
  let tag : TapeCover (Tag M.p) := TapeCover.fin (M.p + 1)
  let word : TapeCover (Word M.w) := TapeCover.word M.w
  let slots := (((edgesCover tag).prod (edgesCover word)).prod word).finFunctions M.m
  let words := (((edgesCover word).finFunctions M.m).prod (word.finFunctions M.m)).finFunctions M.d
  (slots.prod words).enumeration
    (fun _ => ((⟨0, 0, 0⟩, ⟨0, 0, 0⟩), 0), fun _ => (fun _ => ⟨0, 0, 0⟩, fun _ => 0))

theorem mean_unit (L : Law A) (f : A → Rat) (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ L.mean f ∧ L.mean f ≤ 1 := by
  have lower := L.mean_mono (fun _ => 0) f (fun a => (h a).1)
  have upper := L.mean_mono f (fun _ => 1) (fun a => (h a).2)
  exact ⟨by simpa only [Law.mean_const] using lower, by simpa only [Law.mean_const] using upper⟩

theorem bit_unit (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> decide

/-- Two games that agree off a bad set of keys differ by at most its weight. -/
theorem mean_bad (e : NonemptyEnumeration K) (f g : K → Rat) (bad : K → Bool)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (agree : ∀ k, bad k = false → f k = g k) :
    ((Law.uniform e).mean f - (Law.uniform e).mean g).abs ≤ TagSetup.badProbability e bad := by
  have point (k : K) : (f k - g k).abs ≤ bit (bad k) := by
    cases hb : bad k
    · rw [agree k hb, Rat.sub_self, Rat.abs_zero]; decide
    · have a := hf k
      have b := hg k
      simp only [bit, ↓reduceIte]
      unfold Rat.abs
      split <;> grind only
  have h := ConcreteSecurity.mean_error (Law.uniform e) f g (fun k => bit (bad k)) point
  rw [Circuits.mean_bit] at h
  exact h

end Spaces

/-! ### A data server's game -/
section DataGame

/-- The sample spaces of a data server's modeled game that the execution
    does not have: uniform label tables, the uniform stream that replaces the
    third seed's expansion, and the simulator's tape. -/
structure DataSpaces (M : Model) where
  random : NonemptyEnumeration (TagSetup.DataTape M.n M.m M.G)
  streams : NonemptyEnumeration (PackedSeeds.DataStream M.d M.m M.p M.w)
  norm : NonemptyEnumeration (PackedSeedBound.DataNorm M.tagDPF M.wordDPF M.n M.m M.k M.d)

def dataKeyIso : Iso (Keys M) (AppendixB.DataKeyTape M.n M.m M.D M.K M.P) :=
  ⟨fun k => ((k.db, (k.stash, k.pad)), k.layout), fun t => ⟨t.1.1, t.1.2.1, t.1.2.2, t.2⟩,
    fun _ => rfl, fun _ => rfl⟩

variable (side : Beaver.Side) (sp : Sampling M) (kv : KeyValue M) (ks : Known M.Seed)
  (ms : DataSpaces M)

/-- The hybrid model's instantiation for a data server. -/
def dataInst : Instantiation (M.params ks) (.data side) :=
  idealInst (M.params ks) (.data side)
    ⟨PackedSecurity.enumerate sp.keys dataKeyIso, ms.random, ms.random, sp.seeds, ms.streams⟩
    (fun kt => ⟨kv.db kt.1.1, kv.stash kt.1.2.1, kv.pad kt.1.2.2⟩) () () () ()

/-- The modeled trial of an observer of a data server's view. It keeps
    running the model on colliding keys. -/
noncomputable def dataTrial (D : Known M.Seed × DataFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) : Trial (M.params ks) (.data side) where
  query := q
  corrupt := C
  Aux := Unit
  rawCoins := PackedSecurity.enumerate (Uniform.prod (coinsEnum sp) (junkEnum M))
    ((ownIso (x := M.params ks) side).trans (unitIso _))
  coins := PackedSecurity.enumerate ms.norm (unitIso _)
  failure := keepRunning (M.params ks) (.data side) ()
    (fun kt => ⟨kv.db kt.1.1, kv.stash kt.1.2.1, kv.pad kt.1.2.2⟩) q C
  test := fun _ known v _ => D (known, forgetData side v)

theorem dataTrial_keeps (D : Known M.Seed × DataFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) :
    KeepsRunning (M.params ks) (.data side) (dataInst side sp kv ks ms)
      (dataTrial side sp kv ks ms D q C) := ⟨rfl⟩

/-- The modeled real game of a data server, as a mean over the execution's
    own sample spaces. -/
theorem data_real (D : Known M.Seed × DataFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) :
    realProbability (M.params ks) (.data side) (dataInst side sp kv ks ms)
        (dataTrial side sp kv ks ms D q C) =
      (Law.uniform sp.seeds).mean fun z => (Law.uniform sp.keys).mean fun k =>
        (Law.uniform (coinsEnum sp)).mean fun c =>
          bit (D (ks, forgetData side (goodCore (M.params ks) (.data side) () q C
            (dataKey (x := M.params ks) k)
            (dataTape (x := M.params ks) (kv.at k) side k (seedsOf (.data side) ks z) c q)))) := by
  have keep := dataTrial_keeps side sp kv ks ms D q C
  rw [realProbability_ideal (M.params ks) (dataInst side sp kv ks ms)
    (dataTrial side sp kv ks ms D q C) () () rfl]
  simp only [rawCore_keepRunning keep]
  change (Law.uniform sp.seeds).mean (fun z =>
    (Law.uniform (PackedSecurity.enumerate (Uniform.prod (coinsEnum sp) (junkEnum M))
        ((ownIso (x := M.params ks) side).trans (unitIso _)))).mean fun u =>
      (Law.uniform (PackedSecurity.enumerate sp.keys dataKeyIso)).mean fun k =>
        bit (D (ks, forgetData side (goodCore (M.params ks) (.data side) () q C k
          (pinned (M.params ks) (.data side) ((opposite (M.params ks) (.data side)).put u.1
            (expanded (M.params ks) (.data side) z))))))) = _
  apply congrArg
  funext z
  rw [ConcreteSecurity.mean_swap, Uniform.mean_enumerate]
  apply congrArg
  funext k
  rw [Uniform.mean_enumerate, Uniform.mean_prod]
  simp only [Iso.trans, unitIso, ownIso, pinned_own, Law.mean_const]
  exact (Uniform.mean_iso (coinsEnum sp) (coinsEnum sp)
    (ownSharesIso (x := M.params ks) (kv.at k) side k q)
    (fun c' => bit (D (ks, forgetData side (goodCore (M.params ks) (.data side) () q C
      (dataKey (x := M.params ks) k)
      (ownTape side c' (seedJunk (seedsOf (.data side) ks z)))))))).symm

/-- With a data server's two seeds fixed, the view experiment and the
    modeled real game differ by at most the weight of the keys with a label
    collision. -/
theorem data_bridge (D : Known M.Seed × DataFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) :
    (actualAt sp kv (.data side) q C ks (fun v => bit (D v)) -
      realProbability (M.params ks) (.data side) (dataInst side sp kv ks ms)
        (dataTrial side sp kv ks ms D q C)).abs ≤
      TagSetup.badProbability sp.keys
        (fun k => BlockStore.dataBad M.db M.stash M.pad (dataKey (x := M.params ks) k)) := by
  rw [data_real]
  unfold actualAt
  apply Law.mean_bound
  intro z
  have coins : (fun k => (Law.uniform sp.shares).mean fun sh => (Law.uniform sp.rest).mean fun rest =>
      bit (D (view kv (.data side) k (seedsOf (.data side) ks z) (join sh rest) q C))) =
      (fun k => (Law.uniform (coinsEnum sp)).mean fun c =>
        bit (D (view kv (.data side) k (seedsOf (.data side) ks z) c q C))) :=
    funext fun k => (coins_mean sp (fun c =>
      bit (D (view kv (.data side) k (seedsOf (.data side) ks z) c q C)))).symm
  rw [coins]
  apply mean_bad
  · exact fun k => mean_unit _ _ (fun c => bit_unit _)
  · exact fun k => mean_unit _ _ (fun c => bit_unit _)
  · intro k good
    apply congrArg
    funext c
    have agrees := data_agrees (x := M.params ks) (kv.at k) side k (seedsOf (.data side) ks z) c q C good
    simp only [view, incident_seedsOf]
    rw [← agrees]

end DataGame

/-! ### The shuffler's tape and game -/
section DealerTape
variable {x : Parameters}

/-- The inverse of `dealerEdges`. -/
def edgesOf {R : Type} (u : AppendixB.RssTape R) : RSSWire.Edges R := ⟨u.next, u.incoming, u.prev⟩

/-- The shuffler's tape from the coins it can see and the masks. -/
def dealerOwn (r : Rest x.model) (j : Junk x.model) : Raw x .dealer :=
  (⟨fun i => ⟨dealerEdges (j.1 i).1.1, dealerEdges (j.1 i).1.2, r.tagTriples i, r.triple i,
      r.queryShare i, (j.1 i).2⟩,
    fun i => (GetCorrect.partyCoins x.tagDPF x.wordDPF .dealer (r.rotation i), r.helper i)⟩,
   fun w => (((r.extra w).blockShare,
      fun i => ⟨dealerEdges ((j.2 w).1 i), (r.extra w).helper i, (r.extra w).triple i⟩), (j.2 w).2))

/-- Every tape of the shuffler arises this way, exactly once. -/
def dealerOwnIso : Iso (Rest x.model × Junk x.model) (Raw x .dealer) where
  toFun u := dealerOwn u.1 u.2
  invFun t :=
    (⟨fun i => (t.1.slots i).query,
      fun i => GetCorrect.rotationCoins x.tagDPF x.wordDPF .dealer (t.1.dpf i).1,
      fun i => (t.1.slots i).tags, fun i => (t.1.dpf i).2, fun i => (t.1.slots i).word,
      fun w => ⟨(t.2 w).1.1, fun i => ((t.2 w).1.2 i).helper, fun i => ((t.2 w).1.2 i).triple⟩⟩,
     (fun i => ((edgesOf (t.1.slots i).tagRSS, edgesOf (t.1.slots i).rowRSS),
        (t.1.slots i).maskedReply),
      fun w => (fun i => edgesOf ((t.2 w).1.2 i).row, (t.2 w).2)))
  left_inv u := by
    have rot (c : GetCorrect.RotationTape x.tagDPF x.wordDPF) :
        GetCorrect.rotationCoins x.tagDPF x.wordDPF .dealer
          (GetCorrect.partyCoins x.tagDPF x.wordDPF .dealer c) = c :=
      (GetCorrect.partyCoinIso x.tagDPF x.wordDPF .dealer).left_inv c
    rcases u with ⟨⟨qs, rotation, tt, helper, triple, extra⟩, j⟩
    simp only [dealerOwn, rot]
    rfl
  right_inv t := by
    have rot (z : StashDPF.Front x.tagDPF x.wordDPF × ((l : StashDPF.Lane) → l.Coin x.tagDPF x.wordDPF)) :
        GetCorrect.partyCoins x.tagDPF x.wordDPF .dealer
          (GetCorrect.rotationCoins x.tagDPF x.wordDPF .dealer z) = z :=
      (GetCorrect.partyCoinIso x.tagDPF x.wordDPF .dealer).right_inv z
    simp only [dealerOwn, rot]
    rfl

/-- Writing the expansions of the shuffler's two seeds and of the third seed
    onto a tape replaces exactly its masks. -/
theorem pinned_dealer (r : Rest x.model) (j : Junk x.model) (z : x.Seed) :
    pinned x .dealer ((opposite x .dealer).put (dealerOwn r j) (expanded x .dealer z)) =
      dealerOwn r (seedJunk (seedsOf .dealer x.known z)) := rfl

theorem dealerTape_own (s : Seeds x.model) (sh : Shares x.model) (r : Rest x.model) :
    dealerTape s (join sh r) = dealerOwn r (seedJunk s) := rfl

end DealerTape

section DealerGame

/-- The sample spaces of the shuffler's modeled game that the execution does
    not have. -/
structure DealerSpaces (M : Model) where
  random : NonemptyEnumeration (TagSetup.DealerTape M.n M.m M.G M.D)
  collisionTables : NonemptyEnumeration (TagSetup.DataTape M.n M.m M.G)
  streams : NonemptyEnumeration (PackedSeeds.DealerStream M.d M.m M.p M.w)
  norm : NonemptyEnumeration (PackedConcrete.DealerTape M.tagDPF M.wordDPF M.n M.m M.k M.d)

def dealerKeyIso : Iso (Keys M) (AppendixB.DealerKeyTape M.n M.m M.D M.K M.P) :=
  ⟨fun k => ((k.db, k.layout), (k.stash, k.pad)), fun t => ⟨t.1.1, t.2.1, t.2.2, t.1.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The first data server's shares, as the shuffler's model takes them. -/
def splitsOf (sh : Shares M) : DealerEpoch.Splits M.n M.m M.p M.w :=
  ⟨sh.blocks, sh.db, sh.stash, sh.dbDummy, sh.pad⟩

variable (sp : Sampling M) (kv : KeyValue M) (ks : Known M.Seed) (ms : DealerSpaces M)
  (sh : Shares M)

/-- The hybrid model's instantiation for the shuffler, with the first data
    server's shares fixed. -/
def dealerInst : Instantiation (M.params ks) .dealer :=
  idealInst (M.params ks) .dealer
    ⟨PackedSecurity.enumerate sp.keys dealerKeyIso, ms.random, ms.collisionTables, sp.seeds,
      ms.streams⟩
    (fun kt => (⟨kv.db kt.1.1, kv.stash kt.2.1, kv.pad kt.2.2⟩,
      ⟨kv.db kt.1.1, kv.stash kt.2.1, kv.pad kt.2.2⟩))
    (fun _ => splitsOf sh) () () ()

/-- The modeled trial of an observer of the shuffler's view. The observer is
    also given the shares the shuffler dealt at `Refresh`. -/
noncomputable def dealerTrial (D : Known M.Seed × DealerFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) : Trial (M.params ks) .dealer where
  query := q
  corrupt := C
  Aux := Unit
  rawCoins := ()
  coins := PackedSecurity.enumerate (Uniform.prod sp.rest (junkEnum M))
    ((dealerOwnIso (x := M.params ks)).trans (unitIso _))
  failure := keepRunning (M.params ks) .dealer (fun _ => splitsOf sh)
    (fun kt => (⟨kv.db kt.1.1, kv.stash kt.2.1, kv.pad kt.2.2⟩,
      ⟨kv.db kt.1.1, kv.stash kt.2.1, kv.pad kt.2.2⟩)) q C
  test := fun _ known v _ => D (known, ((sh.key.1, sh.blocks, sh.dbDummy), forgetDealer v))

theorem dealerTrial_keeps (D : Known M.Seed × DealerFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) :
    KeepsRunning (M.params ks) .dealer (dealerInst sp kv ks ms sh)
      (dealerTrial sp kv ks sh D q C) := ⟨rfl⟩

/-- The modeled real game of the shuffler, as a mean over the execution's
    own sample spaces. -/
theorem dealer_real (D : Known M.Seed × DealerFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) :
    realProbability (M.params ks) .dealer (dealerInst sp kv ks ms sh)
        (dealerTrial sp kv ks sh D q C) =
      (Law.uniform sp.seeds).mean fun z => (Law.uniform sp.keys).mean fun k =>
        (Law.uniform sp.rest).mean fun rest =>
          bit (D (ks, ((sh.key.1, sh.blocks, sh.dbDummy),
            forgetDealer (goodCore (M.params ks) .dealer (fun _ => splitsOf sh) q C
              (dealerKey (x := M.params ks) k)
              (dealerTape (x := M.params ks) (seedsOf .dealer ks z) (join sh rest)))))) := by
  have keep := dealerTrial_keeps sp kv ks ms sh D q C
  rw [realProbability_ideal (M.params ks) (dealerInst sp kv ks ms sh)
    (dealerTrial sp kv ks sh D q C) () () rfl]
  simp only [rawCore_keepRunning keep]
  change (Law.uniform sp.seeds).mean (fun z =>
    (Law.uniform (PackedSecurity.enumerate (Uniform.prod sp.rest (junkEnum M))
        ((dealerOwnIso (x := M.params ks)).trans (unitIso _)))).mean fun u =>
      (Law.uniform (PackedSecurity.enumerate sp.keys dealerKeyIso)).mean fun k =>
        bit (D (ks, ((sh.key.1, sh.blocks, sh.dbDummy),
          forgetDealer (goodCore (M.params ks) .dealer (fun _ => splitsOf sh) q C k
            (pinned (M.params ks) .dealer ((opposite (M.params ks) .dealer).put u.1
              (expanded (M.params ks) .dealer z)))))))) = _
  apply congrArg
  funext z
  rw [ConcreteSecurity.mean_swap, Uniform.mean_enumerate]
  apply congrArg
  funext k
  rw [Uniform.mean_enumerate, Uniform.mean_prod]
  simp only [Iso.trans, unitIso, dealerOwnIso, pinned_dealer, Law.mean_const]
  rfl

/-- With the shuffler's two seeds and the first data server's shares fixed,
    the view experiment and the modeled real game differ by at most the
    weight of the keys with a label collision. -/
theorem dealer_bridge (D : Known M.Seed × DealerFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) :
    (((Law.uniform sp.seeds).mean fun z => (Law.uniform sp.keys).mean fun k =>
        (Law.uniform sp.rest).mean fun rest =>
          bit (D (view kv .dealer k (seedsOf .dealer ks z) (join sh rest) q C))) -
      realProbability (M.params ks) .dealer (dealerInst sp kv ks ms sh)
        (dealerTrial sp kv ks sh D q C)).abs ≤
      TagSetup.badProbability sp.keys
        (fun k => BlockStore.dealerBad M.db M.stash M.pad (dealerKey (x := M.params ks) k)) := by
  rw [dealer_real]
  apply Law.mean_bound
  intro z
  apply mean_bad
  · exact fun k => mean_unit _ _ (fun c => bit_unit _)
  · exact fun k => mean_unit _ _ (fun c => bit_unit _)
  · intro k good
    apply congrArg
    funext rest
    have agrees := dealer_agrees (x := M.params ks) k (seedsOf .dealer ks z) (join sh rest) q C good
      (fun _ => splitsOf sh) rfl
    simp only [view, incident_seedsOf]
    rw [agrees]
    rfl

/-- The shares can be drawn first. -/
theorem actualAt_dealer (q : Trace M.n M.m) (C : Fin M.m → Bool)
    (f : Known M.Seed × DealerFull M → Rat) :
    actualAt sp kv .dealer q C ks f =
      (Law.uniform sp.shares).mean fun sh => (Law.uniform sp.seeds).mean fun z =>
        (Law.uniform sp.keys).mean fun k => (Law.uniform sp.rest).mean fun rest =>
          f (view kv .dealer k (seedsOf .dealer ks z) (join sh rest) q C) := by
  unfold actualAt
  rw [ConcreteSecurity.mean_swap (Law.uniform sp.shares) (Law.uniform sp.seeds)]
  apply congrArg
  funext z
  rw [ConcreteSecurity.mean_swap (Law.uniform sp.shares) (Law.uniform sp.keys)]

end DealerGame

end Shark.Protocol
