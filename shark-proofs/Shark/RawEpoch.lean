import Shark.AppendixB
import Shark.RawSlot
import Shark.SetupShares

/-! The raw data-server projection begins after the shared-output PRF and
private-channel hybrids, conditional on keys, tables, and an access trace.
The primitive call shares are in own-share coordinates (see SetupShares).
All RSS edge coins, both keys of each DPF, and all five Beaver triples per
word/request are then generated and evaluated by their actual protocols. -/
namespace Shark.RawEpoch
open StashDPF (Tag Word Scheme)
open AppendixB (RssTape DataSetup DataSlot DataSlotCoins)
abbrev Side := Beaver.Side

/-- An invertible change of later coins depending on the *original* earlier
tape. The inverse recovers that earlier tape before inverting the later map. -/
def fiber (e : Iso A C) (late : A → Iso B D) : Iso (A × B) (C × D) where
  toFun t := (e.toFun t.1, (late t.1).toFun t.2)
  invFun u := (e.invFun u.1, (late (e.invFun u.1)).invFun u.2)
  left_inv t := by simp only [e.left_inv, Iso.left_inv]
  right_inv u := by simp only [e.right_inv, Iso.right_inv]

def node : Side → RSSWire.Node | .first => .one | .second => .two

def parts (x : R × R) (edges : RSSWire.Edges R) [Lean.Grind.CommRing R] : StashDPF.RSS R :=
  let v := RSSWire.pieces x edges
  fun s => match s with | .dealer => v.2.1 | .one => v.2.2 | .two => v.1

theorem parts_total [Lean.Grind.CommRing R] (x : R × R) (e : RSSWire.Edges R) :
    StashDPF.total (parts x e) = ArithmeticWire.total x := by
  have h := RSSWire.reconstruct x e
  simp only [parts, StashDPF.total, ArithmeticWire.total]; grind only

theorem parts_local [Lean.Grind.CommRing R] (s : Side) (x : R × R) (e : RSSWire.Edges R) :
    StashDPF.components (AppendixB.party s) (parts x e) =
      AppendixB.pairOf (RSSWire.real (node s) x e) := by cases s <;> rfl

def rssIso [Lean.Grind.CommRing R] (s : Side) (x : R × R) : Iso (RSSWire.Edges R) (RssTape R) :=
  match s with
  | .first => ⟨fun e => ⟨e.e01,e.e12,e.e20-e.e01⟩,fun u => ⟨u.prev,u.next,u.incoming+u.prev⟩,
    by rintro ⟨_,_,_⟩; congr 1; grind only, by rintro ⟨_,_,_⟩; congr 1; grind only⟩
  | .second => ⟨fun e => ⟨e.e12,e.e20,x.1+e.e01-e.e12⟩,fun u => ⟨u.incoming+u.prev-x.1,u.prev,u.next⟩,
    by rintro ⟨_,_,_⟩; congr 1; grind only, by rintro ⟨_,_,_⟩; congr 1; grind only⟩

theorem rss_agrees [Lean.Grind.CommRing R] (s : Side) (x : R × R) (e : RSSWire.Edges R) :
    AppendixB.rss (ArithmeticWire.own s x) ((rssIso s x).toFun e) = RSSWire.real (node s) x e := by
  cases s <;> rfl

def sharing [Sub R] (s : Side) (v own : R) : R × R :=
  match s with | .first => (own,v-own) | .second => (v-own,own)

@[simp] theorem own_sharing [Lean.Grind.CommRing R] (s : Side) (v own : R) :
    ArithmeticWire.own s (sharing s v own) = own := by cases s <;> rfl

@[simp] theorem sum_sharing [Lean.Grind.CommRing R] (s : Side) (v own : R) :
    ArithmeticWire.total (sharing s v own) = v := by
  cases s <;> simp only [sharing,ArithmeticWire.total] <;> grind only

structure BaseSlot (p k w : Nat) where
  ownQuery : BitVec k
  stashTag : Tag p
  dbTag : Tag p
  mask : Word w

structure Base (n m p k w : Nat) where
  setup : DataSetup n m p w
  slot : Fin m → BaseSlot p k w

structure Fixed (n m k p w : Nat) (G : Type) where
  pub : AppendixB.Public n k w p G
  tables : TagSetup.DataTape n m G
  trace : Trace n m
  corrupt : Fin m → Bool

variable [DecidableEq G] (f : Fixed n m k p w G)

def tags := TagSetup.dataReal f.trace f.tables
def logical (i : Fin m) := TagSetup.selected f.tables.1.2 f.trace i
def physical (i : Fin m) := f.tables.2.toFun (logical f i)
def stored (i : Fin m) := ((tags f).requests i).2.1.elim 0 (shuffledBlock f.tables.2 f.pub.database)
def wanted (i : Fin m) := f.pub.label (f.tables.1.2 (.inl (f.trace i)))
def ownWord (base : Base n m p k w) (i : Fin m) := ((tags f).requests i).2.1.elim 0 base.setup.blocks

abbrev Edges (m p w : Nat) := Fin m → RSSWire.Edges (Tag p) × RSSWire.Edges (Word w)
def queryPair (s : Side) (base : Base n m p k w) (i : Fin m) :=
  sharing s (wanted f i) (base.slot i).stashTag
def payloadPair (s : Side) (base : Base n m p k w) (i : Fin m) :=
  sharing s (stored f i) (ownWord f base i)

abbrev Early (n m p k w : Nat) := Base n m p k w × Edges m p w

def qparts (s : Side) (e : Early n m p k w) (i : Fin m) :=
  parts (queryPair f s e.1 i) (e.2 i).1
def rparts (s : Side) (e : Early n m p k w) (i : Fin m) : StashDPF.Row p w :=
  (f.pub.label ((tags f).requests i).2.2, parts (payloadPair f s e.1 i) (e.2 i).2)
def prevRows (s : Side) (e : Early n m p k w) (i : Fin m) :=
  AppendixB.earlier i (rparts f s e)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
abbrev CoinsDPF := GetCorrect.RotationTape T W × Word w
abbrev Mid (n m k : Nat) := Early n m p k w × (Fin m → CoinsDPF T W)
abbrev Tape (n m k : Nat) := Mid T W n m k × (Fin m → RawSlot.DataRaw p w)

def scan (s : Side) (e : Early n m p k w) (i : Fin m) (r : CoinsDPF T W) :=
  let party := AppendixB.party s
  let q := qparts f s e i
  let rows := prevRows f s e i
  StashDPF.real T W party q rows (GetCorrect.helperWords T W party q rows)
    (GetCorrect.partyCoins T W party r.1,r.2)

def answers (s : Side) (e : Early n m p k w) (i : Fin m) (r : CoinsDPF T W) :=
  GetCorrect.lookup T W (qparts f s e i) (prevRows f s e i) r.1 r.2

theorem output_agrees (s : Side) (e : Early n m p k w) (i : Fin m) (r : CoinsDPF T W) :
    (scan f T W s e i r).output = some (ArithmeticWire.own s (answers f T W s e i r)) := by
  have h := GetCorrect.role_output T W (AppendixB.party s) (qparts f s e i) (prevRows f s e i) r.1 r.2
  cases s <;> exact h

def inputs (s : Side) (e : Early n m p k w) (i : Fin m) (r : CoinsDPF T W) : RawSlot.Inputs p k w :=
  let u := e.1.slot i
  let a := answers f T W s e i r
  let index := f.pub.encode (f.trace i)
  { tags := ⟨(a.1.flagTag,a.2.flagTag),
      sharing s (f.pub.label (f.tables.1.1 (.inl (f.trace i)))) u.dbTag,
      sharing s (f.pub.label (f.tables.1.1 (.inr i))) (e.1.setup.dbDummy i),
      queryPair f s e.1 i,
      sharing s (f.pub.label (f.tables.1.2 (.inr i))) (e.1.setup.stashDummy i)⟩
    flagWord := (a.1.flagWord,a.2.flagWord)
    stashBlock := (a.1.block,a.2.block)
    dbBlock := payloadPair f s e.1 i
    corrupt := f.corrupt i
    index := index
    query := (sharing s index u.ownQuery).1
    mask := u.mask }

def raw (s : Side) (t : Tape T W n m k) : AppendixB.DataEpochView T W n m k G :=
  let e := t.1.1
  let slot (i : Fin m) : DataSlot T W k :=
    let u := e.1.slot i
    let rs := e.2 i
    let d := t.1.2 i
    let a := RawSlot.dataReal s (inputs f T W s e i d) (t.2 i)
    ⟨u.ownQuery,u.stashTag,u.dbTag,RSSWire.real (node s) (queryPair f s e.1 i) rs.1,
     RSSWire.real (node s) (payloadPair f s e.1 i) rs.2,scan f T W s e i d,a.1.1,a.1.2,a.2⟩
  (tags f,e.1.setup,slot)


theorem stored_eq (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (i : Fin m) : stored f i = shuffledBlock f.tables.2 f.pub.database (f.tables.2.toFun (accessed f.trace i)) := by
  simp [stored,tags,TagSetup.dataReal,TagSetup.lookup_correct _ di,TagSetup.selected_eq _ si]

private theorem answers_correct (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) (e : Early n m p k w) (i : Fin m) (d : CoinsDPF T W) :
    let a := answers f T W s e i d
    StashDPF.plus a.1 a.2 = GetCorrect.bitAnswer (GetCorrect.hit f.trace i) (f.pub.database (f.trace i)) := by
  apply GetCorrect.epoch_lookup_rows T W (fun a => f.pub.label (f.tables.1.2 a))
    (fun _ _ h => si (f.pub.label_injective h)) f.tables.2 f.pub.database
  · simp [qparts,queryPair,parts_total,wanted]
  · intro j
    simp [rparts,tags,TagSetup.dataReal,TagSetup.selected_eq _ si]
  · intro j
    simp [rparts,payloadPair,parts_total,stored_eq f di si]

omit [DecidableEq G] in
private theorem label_choose (s : Side) (flag : ArithmeticWire.Pair (Tag p)) (labels : Addr n m → G)
    (i : Fin m) (a b : Tag p) (good : ArithmeticWire.total flag = if GetCorrect.hit f.trace i then 1 else 0) :
    ArithmeticWire.selected flag (sharing s (f.pub.label (labels (.inl (f.trace i)))) a)
      (sharing s (f.pub.label (labels (.inr i))) b) = f.pub.label (labels (accessed f.trace i)) := by
  rw [ArithmeticWire.selected_bit (GetCorrect.hit f.trace i) _ _ _ good]
  simp only [sum_sharing]
  by_cases h : firstAccess f.trace i
  · rw [accessed_of_first _ _ h]
    have hh : GetCorrect.hit f.trace i = false := decide_eq_false (fun n => n h)
    rw [hh]; rfl
  · rw [accessed_of_repeat _ _ h]
    have hh : GetCorrect.hit f.trace i = true := by simp [GetCorrect.hit,h]
    rw [hh]; rfl

def aux (s : Side) (base : Base n m p k w) (i : Fin m) : RawSlot.DataLocal p k w :=
  let u := base.slot i
  let z := (tags f).requests i
  ⟨u.dbTag,base.setup.dbDummy i,u.stashTag,base.setup.stashDummy i,
   f.pub.label z.1,f.pub.label z.2.2,u.ownQuery,ownWord f base i,u.mask,
   AppendixB.client s f.pub (disclose f.corrupt f.trace i) u.ownQuery⟩

private theorem retained_eq (s : Side) (e : Early n m p k w) (i : Fin m) (d : CoinsDPF T W) :
    (scan f T W s e i d).output = some (RawSlot.retained s (inputs f T W s e i d)) := by
  rw [output_agrees]
  cases s <;> rfl

theorem aux_eq (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) (e : Early n m p k w) (i : Fin m) (d : CoinsDPF T W) :
    aux f s e.1 i = RawSlot.sideInputs s (inputs f T W s e i d) := by
  let a := answers f T W s e i d
  have ok := answers_correct f T W di si s e i d
  have ht : ArithmeticWire.total (a.1.flagTag,a.2.flagTag) = if GetCorrect.hit f.trace i then 1 else 0 := by
    change (StashDPF.plus a.1 a.2).flagTag = _
    rw [show StashDPF.plus a.1 a.2 = _ from ok]; cases GetCorrect.hit f.trace i <;> rfl
  have hw : ArithmeticWire.total (a.1.flagWord,a.2.flagWord) = if GetCorrect.hit f.trace i then 1 else 0 := by
    change (StashDPF.plus a.1 a.2).flagWord = _
    rw [show StashDPF.plus a.1 a.2 = _ from ok]; cases GetCorrect.hit f.trace i <;> rfl
  have hb : ArithmeticWire.total (a.1.block,a.2.block) =
      if GetCorrect.hit f.trace i then f.pub.database (f.trace i) else 0 := by
    change (StashDPF.plus a.1 a.2).block = _
    rw [show StashDPF.plus a.1 a.2 = _ from ok]; cases GetCorrect.hit f.trace i <;> rfl
  have w := ArithmeticWire.word_selected (GetCorrect.hit f.trace i) _ (a.1.block,a.2.block)
    (payloadPair f s e.1 i) hw
  have result : ArithmeticWire.wordValue (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block)
      (payloadPair f s e.1 i) = f.pub.database (f.trace i) := by
    rw [w,hb]
    simp only [payloadPair,sum_sharing,stored_eq f di si]
    by_cases first : firstAccess f.trace i
    · rw [accessed_of_first _ _ first]
      rw [show GetCorrect.hit f.trace i = false from decide_eq_false (fun n => n first)]
      simp [shuffledBlock,f.tables.2.left_inv]
    · simp [GetCorrect.hit,first]
  have read := label_choose f s _ f.tables.1.1 i (e.1.slot i).dbTag (e.1.setup.dbDummy i) ht
  have app := label_choose f s _ f.tables.1.2 i (e.1.slot i).stashTag (e.1.setup.stashDummy i) ht
  dsimp only [a] at read app result
  simp only [payloadPair] at result
  simp only [RawSlot.sideInputs, RawSlot.client, inputs,
    aux, queryPair, wanted, read, app, own_sharing, result, payloadPair,
    tags, TagSetup.dataReal, TagSetup.selected_eq _ si, RawSlot.DataLocal.mk.injEq]
  cases s <;> by_cases hx : f.corrupt i = true <;>
    simp [AppendixB.client,disclose,hx,ArithmeticWire.own,sharing] <;> grind only


abbrev NormEdges (m p w : Nat) := Fin m → RssTape (Tag p) × RssTape (Word w)
abbrev NormalTape (n m k : Nat) :=
  (((Base n m p k w × NormEdges m p w) × (Fin m → StashDPF.LookupTape T W)) ×
    (Fin m → RawSlot.DataCoins p w))

def pack (t : NormalTape T W n m k) : AppendixB.DataCoins T W n m k :=
  let b := t.1.1.1
  let edges := t.1.1.2
  { setup := b.setup
    slots := fun i =>
      let u := b.slot i
      ⟨u.ownQuery,u.stashTag,u.dbTag,(edges i).1,(edges i).2,(t.2 i).1,(t.2 i).2,u.mask⟩
    dpf := t.1.2 }

def packIso : Iso (NormalTape T W n m k) (AppendixB.DataCoins T W n m k) where
  toFun := pack T W
  invFun c :=
    let b : Base n m p k w := ⟨c.setup,fun i =>
      ⟨(c.slots i).query,(c.slots i).stashTag,(c.slots i).dbTag,(c.slots i).responseMask⟩⟩
    (((b,fun i => ((c.slots i).tagRSS,(c.slots i).rowRSS)),c.dpf),
      fun i => ((c.slots i).tagGates,(c.slots i).wordGate))
  left_inv _ := rfl
  right_inv _ := rfl

def earlyIso (s : Side) : Iso (Early n m p k w) (Base n m p k w × NormEdges m p w) :=
  fiber (Iso.refl _) fun b => Iso.pi fun i =>
    (rssIso s (queryPair f s b i)).prod (rssIso s (payloadPair f s b i))

private theorem firstLookup (s : Side) (e : Early n m p k w) (i : Fin m) :
    UniformEquivalent (scan f T W s e i)
      (StashDPF.hybrid T W 0 (AppendixB.party s)
        (StashDPF.components (AppendixB.party s) (qparts f s e i))
        (StashDPF.localRows (AppendixB.party s) (prevRows f s e i))
        (wanted f i)) := by
  obtain ⟨iso,h⟩ := StashDPF.real_eq_hybrid_zero T W (AppendixB.party s) (qparts f s e i)
    (prevRows f s e i) (GetCorrect.helperWords T W (AppendixB.party s)
      (qparts f s e i) (prevRows f s e i))
  refine ⟨((GetCorrect.partyCoinIso T W (AppendixB.party s)).prod (Iso.refl _)).trans iso, ?_⟩
  intro c
  have hq : StashDPF.total (qparts f s e i) = wanted f i := by simp [qparts,parts_total,queryPair]
  rw [← hq]
  exact h ((GetCorrect.partyCoinIso T W (AppendixB.party s)).toFun c.1,c.2)

noncomputable def midIso (s : Side) :
    Iso (Mid T W n m k) ((Base n m p k w × NormEdges m p w) × (Fin m → StashDPF.LookupTape T W)) :=
  fiber (earlyIso f s) fun e => Iso.pi fun i => (firstLookup f T W s e i).choose

private theorem lastGates (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) (mid : Mid T W n m k) (i : Fin m) :
    UniformEquivalent (RawSlot.dataReal s (inputs f T W s mid.1 i (mid.2 i)))
      (RawSlot.dataNext T W s (fun _ => aux f s mid.1.1 i) (scan f T W s mid.1 i (mid.2 i))) :=
  RawSlot.data_normalizes T W s _ _ _ (retained_eq f T W s mid.1 i (mid.2 i))
    (aux_eq f T W di si s mid.1 i (mid.2 i))

noncomputable def dataIso (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) : Iso (Tape T W n m k) (AppendixB.DataCoins T W n m k) :=
  (fiber (midIso f T W s) fun mid => Iso.pi fun i => (lastGates f T W di si s mid i).choose).trans
    (packIso T W)

def normalized (s : Side) (u : AppendixB.DataCoins T W n m k) : AppendixB.DataEpochView T W n m k G :=
  AppendixB.dataEpoch T W s f.pub (disclose f.corrupt f.trace) (tags f) u.setup u.slots
    (AppendixB.atCut T W 0 (AppendixB.party s) (wanted f) u.dpf)



/-- Whole data-provider epoch, on the good-label event. The dependent tape
bijection orders the work by protocol dependency: shared PRF outputs and
table shares, then all RSS conversions, then the three DPF rotations at each
slot, and finally the Beaver gates that consume those precise scan outputs.
On this event the previous read positions are determined by the logical
history, which permits this ordering without changing a sent message. -/
theorem data_agrees (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) (t : Tape T W n m k) :
    normalized f T W s ((dataIso f T W di si s).toFun t) = raw f T W s t := by
  let e := t.1.1
  let u := (dataIso f T W di si s).toFun t
  let rowV i := AppendixB.rss (ownWord f e.1 i) (u.slots i).rowRSS
  let qV i := AppendixB.rss (e.1.slot i).stashTag (u.slots i).tagRSS
  have rowEq (i : Fin m) : rowV i = RSSWire.real (node s) (payloadPair f s e.1 i) (e.2 i).2 := by
    have he := rss_agrees s (payloadPair f s e.1 i) (e.2 i).2
    rw [show ArithmeticWire.own s (payloadPair f s e.1 i) = ownWord f e.1 i from own_sharing ..] at he
    exact he
  have qEq (i : Fin m) : qV i = RSSWire.real (node s) (queryPair f s e.1 i) (e.2 i).1 := by
    have he := rss_agrees s (queryPair f s e.1 i) (e.2 i).1
    rw [show ArithmeticWire.own s (queryPair f s e.1 i) = (e.1.slot i).stashTag from own_sharing ..] at he
    exact he
  let localLabels i := f.pub.label ((tags f).requests i).2.2
  let rowList i := AppendixB.earlier i (fun j => (localLabels j,AppendixB.pairOf (rowV j)))
  have rowsEq (i : Fin m) : rowList i = StashDPF.localRows (AppendixB.party s) (prevRows f s e i) := by
    simp only [rowList,localLabels,prevRows,StashDPF.localRows,AppendixB.earlier,List.map_map,
      Function.comp_def, rparts, parts_local, rowEq]
  let seen i := AppendixB.atCut T W 0 (AppendixB.party s) (wanted f) u.dpf i
    (AppendixB.pairOf (qV i)) (rowList i)
  have scanEq (i : Fin m) : seen i = scan f T W s e i (t.1.2 i) := by
    simp only [seen,AppendixB.atCut,Nat.zero_sub,qEq,rowsEq, ← parts_local]
    exact (firstLookup f T W s e i).choose_spec (t.1.2 i)
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  let gates := (lastGates f T W di si s t.1 i).choose.toFun (t.2 i)
  have hg : RawSlot.dataNext T W s (fun _ => aux f s e.1 i) (scan f T W s e i (t.1.2 i))
      gates = RawSlot.dataReal s (inputs f T W s e i (t.1.2 i)) (t.2 i) :=
    (lastGates f T W di si s t.1 i).choose_spec (t.2 i)
  apply (AppendixB.DataSlot.mk.injEq ..).mpr
  refine ⟨rfl,rfl,rfl,qEq i,rowEq i,scanEq i,?_,?_,?_⟩
  · change (RawSlot.dataNext T W s (fun _ => aux f s e.1 i) (seen i) gates).1.1 = _
    rw [scanEq,hg]
  · change (RawSlot.dataNext T W s (fun _ => aux f s e.1 i) (seen i) gates).1.2 = _
    rw [scanEq,hg]
  · change (RawSlot.dataNext T W s (fun _ => aux f s e.1 i) (seen i) gates).2 = _
    rw [scanEq,hg]

theorem data_normalizes (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) : UniformEquivalent (raw f T W s) (normalized f T W s) :=
  ⟨dataIso f T W di si s,data_agrees f T W di si s⟩

/-- Direct specialization to the zero-cut keyed sampler in Appendix B. -/
theorem data_to_hybrid (pub : AppendixB.Public n k w p G)
    (db : D → Tags.Table n m G) (stash : K → Fin n → G) (pad : P → Fin m → G)
    (s : Side) (q : Trace n m) (C : Fin m → Bool) (kt : AppendixB.DataKeyTape n m D K P)
    (di : Function.Injective (db kt.1.1)) (si : Function.Injective (Tags.keyedTable stash pad kt.1.2)) :
    UniformEquivalent (raw ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩ T W s)
      (AppendixB.dataHybrid T W pub db stash pad s q (disclose C q) 0 kt) :=
  data_normalizes _ T W di si s

end Shark.RawEpoch
