import Shark.Channels
import Shark.BlockStore

namespace Shark.ChannelsRaw
open Channels AppendixB
open StashDPF (Scheme Tag Word)

/-- Coordinates of a finite uniform tape that may instead be set by public
    context (here, masks derived from a disclosed pair of edge seeds). -/
structure Coordinates (A C : Type) where
  get : A → C
  put : A → C → A
  read_write : ∀ a c, get (put a c) = c
  write_read : ∀ a, put a (get a) = a
  overwrite : ∀ a c d, put (put a c) d = put a d

private def separate (L : Coordinates A C) (fixed : C) :
    Iso A ({a : A // L.get a = fixed} × C) where
  toFun a := (⟨L.put a fixed, L.read_write ..⟩, L.get a)
  invFun x := L.put x.1.1 x.2
  left_inv a := by simp only [L.overwrite, L.write_read]
  right_inv := by
    rintro ⟨⟨a, ha⟩, c⟩
    apply Prod.ext
    · apply Subtype.ext
      simp only [L.overwrite, ← ha, L.write_read]
    · exact L.read_write ..

/-- Restrict a tape coupling to a fiber. This proof does not condition on
    the probability of guessing an exposed seed or its entire stream. -/
def restricted (L : Coordinates A C) (M : Coordinates B C) (e : Iso A B)
    (same : ∀ a, M.get (e.toFun a) = L.get a) (c : C) :
    Iso {a : A // L.get a = c} {b : B // M.get b = c} where
  toFun a := ⟨e.toFun a.1, (same a.1).trans a.2⟩
  invFun b := ⟨e.invFun b.1, by rw [← same, e.right_inv]; exact b.2⟩
  left_inv x := Subtype.ext (e.left_inv _)
  right_inv y := Subtype.ext (e.right_inv _)

theorem pinned (L : Coordinates A C) (M : Coordinates B C) (e : Iso A B)
    (same : ∀ a, M.get (e.toFun a) = L.get a) (c : C)
    (raw : A → V) (norm : B → V) (agrees : ∀ a, norm (e.toFun a) = raw a) :
    UniformEquivalent (fun a => raw (L.put a c)) (fun b => norm (M.put b c)) := by
  let iso := ((separate L c).trans ((restricted L M e same c).prod (Iso.refl _))).trans
    (separate M c).symm
  refine ⟨iso, fun a => ?_⟩
  change norm (M.put (M.put (e.toFun (L.put a c)) (L.get a)) c) = raw (L.put a c)
  have getEq := (same (L.put a c)).trans (L.read_write a c)
  have fixEq := M.write_read (e.toFun (L.put a c))
  rw [getEq] at fixEq
  rw [M.overwrite, fixEq, agrees]

abbrev MaskPair (p w : Nat) := (Tag p × Tag p) × (Word w × Word w)
abbrev DataMasks (m p w : Nat) := Fin m → MaskPair p w × Word w
abbrev DealerMasks (m p w : Nat) := Fin m → MaskPair p w

private def readEdge (s : Beaver.Side) (e : RSSWire.Edges R) :=
  match s with | .first => (e.e01,e.e12) | .second => (e.e12,e.e20)

private def writeEdge (s : Beaver.Side) (e : RSSWire.Edges R) (c : R × R) :=
  match s with
  | .first => {e with e01 := c.1, e12 := c.2}
  | .second => {e with e12 := c.1, e20 := c.2}

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

def rawCoordinates (s : Beaver.Side) : Coordinates (RawEpoch.Tape T W n m k) (DataMasks m p w) where
  get t i := ((readEdge s (t.1.1.2 i).1, readEdge s (t.1.1.2 i).2), (t.1.1.1.slot i).mask)
  put t c :=
    let b := t.1.1.1
    let b' := {b with slot := fun i => {(b.slot i) with mask := (c i).2}}
    let e' i := (writeEdge s (t.1.1.2 i).1 (c i).1.1, writeEdge s (t.1.1.2 i).2 (c i).1.2)
    (((b',e'),t.1.2),t.2)
  read_write := by cases s <;> intros <;> rfl
  write_read := by cases s <;> intros <;> rfl
  overwrite := by cases s <;> intros <;> rfl

private def readRss (t : RssTape R) := (t.prev,t.next)
private def writeRss (t : RssTape R) (c : R × R) := {t with prev := c.1, next := c.2}

def dataCoordinates : Coordinates (DataCoins T W n m k) (DataMasks m p w) where
  get t i := ((readRss (t.slots i).tagRSS,readRss (t.slots i).rowRSS),(t.slots i).responseMask)
  put t c := {t with slots := fun i =>
    let u := t.slots i
    {u with tagRSS := writeRss u.tagRSS (c i).1.1, rowRSS := writeRss u.rowRSS (c i).1.2,
            responseMask := (c i).2}}
  read_write := by intros; rfl
  write_read := by intros; rfl
  overwrite := by intros; rfl

def dealerCoordinates : Coordinates (DealerCoins T W m k) (DealerMasks m p w) where
  get t i := (readRss (t.slots i).tagRSS,readRss (t.slots i).rowRSS)
  put t c := {t with slots := fun i =>
    let u := t.slots i
    {u with tagRSS := writeRss u.tagRSS (c i).1, rowRSS := writeRss u.rowRSS (c i).2}}
  read_write := by intros; rfl
  write_read := by intros; rfl
  overwrite := by intros; rfl

def dataMasks (s : Beaver.Side) (expand : Expand m p w Seed) (seeds : Known Seed) : DataMasks m p w :=
  fun i =>
    let prev := expand (match s with | .first => .dealerOne | .second => .oneTwo) seeds.prev i
    let next := expand (match s with | .first => .oneTwo | .second => .twoDealer) seeds.next i
    (((prev.rssTag,next.rssTag),(prev.rssBlock,next.rssBlock)),
      match s with | .first => next.reply | .second => prev.reply)

def dealerMasks (expand : Expand m p w Seed) (seeds : Known Seed) : DealerMasks m p w :=
  fun i =>
    let prev := expand .twoDealer seeds.prev i
    let next := expand .dealerOne seeds.next i
    ((prev.rssTag,next.rssTag),(prev.rssBlock,next.rssBlock))

def pinRawData (s : Beaver.Side) (expand : Expand m p w Seed) (seeds : Known Seed)
    (t : RawEpoch.Tape T W n m k) :=
  (rawCoordinates T W s).put t (dataMasks s expand seeds)

theorem data_preserves [DecidableEq G] (f : RawEpoch.Fixed n m k p w G)
    (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Beaver.Side) (t : RawEpoch.Tape T W n m k) :
    (dataCoordinates T W).get ((RawEpoch.dataIso f T W di si s).toFun t) = (rawCoordinates T W s).get t := by
  cases s <;> rfl

theorem dealer_preserves (pub : Public n k w p G) (labels : Tags.Table n m G)
    (layout : Layout n m) (q : Trace n m) (splits : DealerEpoch.Splits n m p w)
    (t : DealerCoins T W m k) :
    (dealerCoordinates T W).get ((DealerEpoch.coupling T W pub labels layout q splits).toFun t) =
    (dealerCoordinates T W).get t := by rfl

theorem data_normalizes [DecidableEq G] (f : RawEpoch.Fixed n m k p w G)
    (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Beaver.Side) (expand : Expand m p w Seed) (seeds : Known Seed) :
    UniformEquivalent (RawEpoch.raw f T W s ∘ pinRawData T W s expand seeds)
      (RawEpoch.normalized f T W s ∘ pinData T W s expand seeds) := by
  exact pinned (rawCoordinates T W s) (dataCoordinates T W) _ (data_preserves T W f di si s)
    (dataMasks s expand seeds) _ _ (RawEpoch.data_agrees f T W di si s)

theorem dealer_normalizes [DecidableEq G] (pub : Public n k w p G)
    (db labels : Tags.Table n m G) (layout : Layout n m) (q : Trace n m)
    (splits : DealerEpoch.Splits n m p w) (key : D) (C : Fin m → Bool)
    (si : Function.Injective labels) (expand : Expand m p w Seed) (seeds : Known Seed) :
    UniformEquivalent
      (DealerEpoch.run T W pub db labels layout q splits key C ∘ pinDealer T W expand seeds)
      (DealerEpoch.normalized T W pub db labels layout q key C ∘ pinDealer T W expand seeds) :=
  pinned (dealerCoordinates T W) (dealerCoordinates T W) _
    (dealer_preserves T W pub labels layout q splits) (dealerMasks expand seeds) _ _
    (DealerEpoch.raw_dealer_agrees T W pub db labels layout q splits key C si)

variable [DecidableEq G] (pub : Public n k w p G) (db : D → Tags.Table n m G)
    (stash : K → Fin n → G) (pad : P → Fin m → G)

/-- The raw game uses the disclosed seeds inside the RSS arithmetic and
    response selection. The failure handler is unrestricted on bad keys. -/
theorem data_raw_bound (s : Beaver.Side) (C : Fin m → Bool) (q : Trace n m)
    (expand : Expand m p w Seed) (seeds : Known Seed) (headers : Fin m → Packet → H)
    (decode : A → Decoder m k p w H GW TW)
    (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (rc : NonemptyEnumeration (RawEpoch.Tape T W n m k × A))
    (nc : NonemptyEnumeration (DataCoins T W n m k × A))
    (badRun : DataKeyTape n m D K P → RawEpoch.Tape T W n m k → DataEpochView T W n m k G)
    (test : A → Known Seed × DataEpochView T W n m k G × GW × TW → Bool) :
    let leak := disclose C q
    let obs := fun a v => test a (attachData T W seeds headers (decode a) v)
    let prep := pinData T W s expand seeds
    let P := fun cut => EpochBound.probability keys nc (fun kt u =>
      dataHybrid T W pub db stash pad s q leak cut kt (prep u)) obs
    let finish := fun (u : DataCoins T W n m k × A) tags => obs u.2 (dataEpoch T W s pub leak
      tags (prep u.1).setup (prep u.1).slots (simulatedLookups T W (party s) (prep u.1).dpf))
    (EpochBound.probability keys rc (fun kt t => BlockStore.dataRun T W pub db stash pad s C q badRun kt
      (pinRawData T W s expand seeds t)) obs -
      EpochBound.probability random nc (fun rt u => dataSimulator T W pub s leak rt (prep u)) obs).abs ≤
      losses P (4*m) + TagSetup.tableAdvantage keys random nc (TagSetup.dataKeys db stash pad)
        (fun u t => finish u (TagSetup.dataReal q t)) +
      TagSetup.tableAdvantage keys random KeyCollisions.unitCoins (TagSetup.dataKeys db stash pad)
        (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length := by
  dsimp only
  let raw := fun kt t => BlockStore.dataRun T W pub db stash pad s C q badRun kt
    (pinRawData T W s expand seeds t)
  let norm := fun kt u => dataHybrid T W pub db stash pad s q (disclose C q) 0 kt (pinData T W s expand seeds u)
  let obs := fun a v => test a (attachData T W seeds headers (decode a) v)
  have couple kt (ok : BlockStore.dataBad db stash pad kt = false) : UniformEquivalent (raw kt) (norm kt) := by
    unfold raw BlockStore.dataRun
    rw [ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have pair := Bool.or_eq_false_iff.mp ok
    exact data_normalizes T W ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩
      (TagSetup.injective_of_no_collision _ pair.1) (TagSetup.injective_of_no_collision _ pair.2) s expand seeds
  have h := EpochBound.transfer keys rc nc raw norm _ couple obs _ _
    (Channels.data_bound T W pub db stash pad s C q expand seeds headers decode keys random nc test)
  have keyBad := KeyCollisions.keyed_tables keys random alphabet (TagSetup.dataKeys db stash pad)
  change TagSetup.badProbability keys (BlockStore.dataBad db stash pad) ≤ _ at keyBad
  have rndBad := TagSetup.data_stash_collision random alphabet
  exact Rat.le_trans h (by dsimp only [EpochBound.probability]; grind only [Rat.add_assoc])

theorem dealer_raw_bound (C : Fin m → Bool) (q : Trace n m)
    (expand : Expand m p w Seed) (seeds : Known Seed) (headers : Fin m → Packet → H)
    (decode : A → Decoder m k p w H GW TW)
    (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (collisionTables : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (coins : NonemptyEnumeration (DealerCoins T W m k × A))
    (splits : DealerKeyTape n m D K P → DealerEpoch.Splits n m p w)
    (badRun : DealerKeyTape n m D K P → DealerCoins T W m k → DealerEpochView T W n m k G D)
    (test : A → Known Seed × DealerEpochView T W n m k G D × GW × TW → Bool) :
    let leak := disclose C q
    let obs := fun a v => test a (attachDealer T W seeds headers (decode a) v)
    let prep := pinDealer T W expand seeds
    let P := fun cut => EpochBound.probability keys coins (fun kt u =>
      dealerHybrid T W pub db stash pad q leak cut kt (prep u)) obs
    let finish := fun (u : DealerCoins T W m k × A) tags => obs u.2 (dealerEpoch T W pub leak
      tags (prep u.1).slots (simulatedLookups T W .dealer (prep u.1).dpf))
    (EpochBound.probability keys coins (fun kt u => BlockStore.dealerRun T W pub db stash pad C q
      splits badRun kt (prep u)) obs -
      EpochBound.probability random coins (fun rt u => dealerSimulator T W pub db leak rt (prep u)) obs).abs ≤
      losses P (4*m) + TagSetup.tableAdvantage keys random coins (TagSetup.dealerKeys stash pad)
        (fun u t => finish u (TagSetup.dealerReal db q t)) +
      TagSetup.tableAdvantage keys collisionTables KeyCollisions.unitCoins (BlockStore.dealerTables db stash pad)
        (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length := by
  dsimp only
  let prep := pinDealer (k := k) T W expand seeds
  let raw := fun kt u => BlockStore.dealerRun T W pub db stash pad C q splits badRun kt (prep u)
  let norm := fun kt u => dealerHybrid T W pub db stash pad q (disclose C q) 0 kt (prep u)
  let obs := fun a v => test a (attachDealer T W seeds headers (decode a) v)
  have couple kt (ok : BlockStore.dealerBad db stash pad kt = false) : UniformEquivalent (raw kt) (norm kt) := by
    unfold raw BlockStore.dealerRun
    rw [ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have si : Function.Injective (Tags.keyedTable stash pad kt.2) :=
      TagSetup.injective_of_no_collision _ (Bool.or_eq_false_iff.mp ok).2
    have selected (i : Fin m) :
        TagSetup.selected (Sum.elim (stash kt.2.1) (pad kt.2.2)) q i = accessed q i :=
      TagSetup.selected_eq _ si q i
    have h := dealer_normalizes T W pub (db kt.1.1) (Tags.keyedTable stash pad kt.2) kt.1.2 q
      (splits kt) kt.1.1 C si expand seeds
    simpa only [norm, prep, dealerHybrid, TagSetup.dealerReal, TagSetup.dealerKeys,
      selected, DealerEpoch.normalized, Function.comp_def, Tags.keyedTable, Sum.elim_inl] using h
  have h := EpochBound.transfer keys coins coins raw norm _ couple obs _ _
    (Channels.dealer_bound T W pub db stash pad C q expand seeds headers decode keys random coins test)
  have keyBad := KeyCollisions.keyed_tables keys collisionTables alphabet (BlockStore.dealerTables db stash pad)
  change TagSetup.badProbability keys (BlockStore.dealerBad db stash pad) ≤ _ at keyBad
  have rndBad := TagSetup.dealer_stash_collision random alphabet
  exact Rat.le_trans h (by dsimp only [EpochBound.probability]; grind only [Rat.add_assoc])

end Shark.ChannelsRaw
