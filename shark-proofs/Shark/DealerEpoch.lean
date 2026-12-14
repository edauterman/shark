import Shark.AppendixB

namespace Shark.DealerEpoch
open StashDPF (Scheme Tag Word RSS)
open AppendixB (Public)
variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

/-- The same three global additive components as the cyclic RSS send and
receive wires, indexed by the party which does not own a copy. -/
def global [Lean.Grind.CommRing R] (x : R × R) (e : RSSWire.Edges R) : RSS R :=
  let (a,b,c) := RSSWire.pieces x e
  fun s => match s with | .dealer => b | .one => c | .two => a

theorem global_total [Lean.Grind.CommRing R] (x : R × R) (e : RSSWire.Edges R) :
    StashDPF.total (global x e) = x.1+x.2 := by
  have h := RSSWire.reconstruct x e
  simp only [global, StashDPF.total] at *
  grind only

/-- The dealer sees its two incident masks and the previous server's component. -/
def edges (u : AppendixB.RssTape R) := RSSWire.fill .dealer u.prev u.next u.incoming

def localCoords [Lean.Grind.CommRing R] (x : R × R) :
    Iso (AppendixB.RssTape R) (AppendixB.RssTape R) where
  toFun u := {u with incoming := x.2 + u.incoming - u.prev}
  invFun u := {u with incoming := u.incoming + u.prev - x.2}
  left_inv := by rintro ⟨a,b,c⟩; simp only [AppendixB.RssTape.mk.injEq]; grind only
  right_inv := by rintro ⟨a,b,c⟩; simp only [AppendixB.RssTape.mk.injEq]; grind only

theorem rss_view [Lean.Grind.CommRing R] (x : R × R) (u : AppendixB.RssTape R) :
    AppendixB.rss 0 ((localCoords x).toFun u) = RSSWire.real .dealer x (edges u) := by
  simp only [AppendixB.rss, RSSWire.simulate, localCoords, RSSWire.real, RSSWire.pieces,
    RSSWire.fill, edges, RSSWire.View.mk.injEq]; grind only

theorem rss_pair [Lean.Grind.CommRing R] (x : R × R) (u : AppendixB.RssTape R) :
    AppendixB.pairOf (RSSWire.real .dealer x (edges u)) =
      StashDPF.components .dealer (global x (edges u)) := rfl

/-- First additive shares conditional on the setup and ideal shared-output
Gold evaluations. The dealer may know the table splits and dummy DB tags. -/
structure Splits (n m p w : Nat) where
  dbBlocks : Addr n m → Word w
  dbTag : Fin m → Tag p
  stashTag : Fin m → Tag p
  dbDummy : Fin m → Tag p
  stashDummy : Fin m → Tag p

variable {G : Type} (pub : Public n k w p G)
    (dbLabels stashLabels : Addr n m → G) (layout : Layout n m) (q : Trace n m)
    (splits : Splits n m p w)

def queryShares (i : Fin m) :=
  GetCorrect.pair (pub.label (stashLabels (.inl (q i)))) (splits.stashTag i)

def fetchedShares (i : Fin m) :=
  let addr := layout.toFun (accessed q i)
  GetCorrect.pair (shuffledBlock layout pub.database addr) (splits.dbBlocks addr)

def queries (slots : Fin m → AppendixB.DealerSlotCoins p k w) (i : Fin m) :=
  global (queryShares pub stashLabels q splits i) (edges (slots i).tagRSS)

def rows (slots : Fin m → AppendixB.DealerSlotCoins p k w) (i : Fin m) : List (StashDPF.Row p w) :=
  AppendixB.earlier i fun j => (pub.label (stashLabels (accessed q j)),
    global (fetchedShares pub layout q splits j) (edges (slots j).rowRSS))

def rawDPF (slots : Fin m → AppendixB.DealerSlotCoins p k w) (i : Fin m)
    (u : StashDPF.LookupTape T W) :=
  let x := queries pub stashLabels q splits slots i
  let rs := rows pub stashLabels layout q splits slots i
  StashDPF.real T W .dealer x rs (GetCorrect.helperWords T W .dealer x rs) u

def answers (slots : Fin m → AppendixB.DealerSlotCoins p k w) (i : Fin m)
    (u : StashDPF.LookupTape T W) :=
  GetCorrect.lookup T W (queries pub stashLabels q splits slots i)
    (rows pub stashLabels layout q splits slots i) (GetCorrect.rotationCoins T W .dealer u.1) u.2

def tagInputs (a : StashDPF.Answer p w × StashDPF.Answer p w) (i : Fin m) :
    ArithmeticWire.TagInputs (Tag p) :=
  ⟨(a.1.flagTag,a.2.flagTag),
    GetCorrect.pair (pub.label (dbLabels (.inl (q i)))) (splits.dbTag i),
    GetCorrect.pair (pub.label (dbLabels (.inr i))) (splits.dbDummy i),
    queryShares pub stashLabels q splits i,
    GetCorrect.pair (pub.label (stashLabels (.inr i))) (splits.stashDummy i)⟩

/-- Projection on a collision-free trace. The address schedule used by this
projection is justified by GetCorrect.get_correct at every prefix. -/
def run (key : D) (C : Fin m → Bool) (u : AppendixB.DealerCoins T W m k) :
    AppendixB.DealerEpochView T W n m k G D :=
  let tags : TagSetup.DealerView n m G D :=
    ⟨key,layout,TagSetup.physicalTable dbLabels layout,fun i => stashLabels (accessed q i)⟩
  let slot (i : Fin m) := Id.run do
    let c := u.slots i
    let x := queryShares pub stashLabels q splits i
    let y := fetchedShares pub layout q splits i
    let a := answers T W pub stashLabels layout q splits u.slots i (u.dpf i)
    return (RSSWire.real .dealer x (edges c.tagRSS), RSSWire.real .dealer y (edges c.rowRSS),
      rawDPF T W pub stashLabels layout q splits u.slots i (u.dpf i),
      ArithmeticWire.dealerReal (tagInputs pub dbLabels stashLabels q splits a i) c.tags
        (C i) (pub.encode (q i)) c.query (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block)
        y c.word c.maskedReply)
  (tags,slot)

def normRSS (u : Fin m → AppendixB.DealerSlotCoins p k w) : Fin m → AppendixB.DealerSlotCoins p k w :=
  fun i => {u i with
    tagRSS := (localCoords (queryShares pub stashLabels q splits i)).toFun (u i).tagRSS
    rowRSS := (localCoords (fetchedShares pub layout q splits i)).toFun (u i).rowRSS}

def undoRSS (u : Fin m → AppendixB.DealerSlotCoins p k w) : Fin m → AppendixB.DealerSlotCoins p k w :=
  fun i => {u i with
    tagRSS := (localCoords (queryShares pub stashLabels q splits i)).invFun (u i).tagRSS
    rowRSS := (localCoords (fetchedShares pub layout q splits i)).invFun (u i).rowRSS}

private def dpfIso (x : RSS (Tag p)) :
    Iso (StashDPF.LookupTape T W) (StashDPF.LookupTape T W) where
  toFun t := (({t.1.1 with genPair := (StashDPF.generatorIso .dealer x).toFun t.1.1.genPair},t.1.2),t.2)
  invFun t := (({t.1.1 with genPair := (StashDPF.generatorIso .dealer x).invFun t.1.1.genPair},t.1.2),t.2)
  left_inv t := by simp only [Iso.left_inv]
  right_inv t := by simp only [Iso.right_inv]

private theorem dpf_agrees (x : RSS (Tag p)) (rs : List (StashDPF.Row p w)) (t : StashDPF.LookupTape T W) :
    StashDPF.hybrid T W 0 .dealer (StashDPF.components .dealer x) (StashDPF.localRows .dealer rs)
      (StashDPF.total x) ((dpfIso T W x).toFun t) =
    StashDPF.real T W .dealer x rs (GetCorrect.helperWords T W .dealer x rs) t := rfl


def firstReply (u : AppendixB.DealerCoins T W m k) (i : Fin m) :=
  let a := answers T W pub stashLabels layout q splits u.slots i (u.dpf i)
  (ArithmeticWire.rawWord (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block)
    (fetchedShares pub layout q splits i) (u.slots i).word).1

private def changeMask (u : AppendixB.DealerCoins T W m k) (f : Fin m → Word w → Word w) :=
  {u with slots := fun i => {u.slots i with maskedReply := f i (u.slots i).maskedReply}}

private theorem changeCancel (u : AppendixB.DealerCoins T W m k) (e : Fin m → Iso (Word w) (Word w)) :
    changeMask T W (changeMask T W u (fun i => (e i).toFun)) (fun i => (e i).invFun) = u := by
  simp only [changeMask, Iso.left_inv]

private def masksIso : Iso (AppendixB.DealerCoins T W m k) (AppendixB.DealerCoins T W m k) where
  toFun u := changeMask T W u (fun i => (Beaver.maskIso (firstReply T W pub stashLabels layout q splits u i)).toFun)
  invFun u := changeMask T W u (fun i => (Beaver.maskIso (firstReply T W pub stashLabels layout q splits u i)).invFun)
  left_inv u := changeCancel T W u _
  right_inv u := changeCancel T W u (fun i => (Beaver.maskIso (firstReply T W pub stashLabels layout q splits u i)).symm)

private def rotationsIso : Iso (AppendixB.DealerCoins T W m k) (AppendixB.DealerCoins T W m k) where
  toFun u := {u with dpf := fun i =>
    (dpfIso T W (queries pub stashLabels q splits u.slots i)).toFun (u.dpf i)}
  invFun u := {u with dpf := fun i =>
    (dpfIso T W (queries pub stashLabels q splits u.slots i)).invFun (u.dpf i)}
  left_inv u := by simp only [Iso.left_inv]
  right_inv u := by simp only [Iso.right_inv]

private def rssIso : Iso (AppendixB.DealerCoins T W m k) (AppendixB.DealerCoins T W m k) where
  toFun u := {u with slots := normRSS pub stashLabels layout q splits u.slots}
  invFun u := {u with slots := undoRSS pub stashLabels layout q splits u.slots}
  left_inv u := by
    obtain ⟨c,d⟩ := u; congr 1; funext i; simp only [undoRSS,normRSS,Iso.left_inv]
  right_inv u := by
    obtain ⟨c,d⟩ := u; congr 1; funext i; simp only [undoRSS,normRSS,Iso.right_inv]

def coupling :=
  ((masksIso T W pub stashLabels layout q splits).trans (rotationsIso T W pub stashLabels q splits)).trans
    (rssIso T W pub stashLabels layout q splits)

theorem query_total (slots : Fin m → AppendixB.DealerSlotCoins p k w) (i : Fin m) :
    StashDPF.total (queries pub stashLabels q splits slots i) = pub.label (stashLabels (.inl (q i))) := by
  rw [queries, global_total]; simp only [queryShares, GetCorrect.pair]; grind only

theorem answer_ok (good : Function.Injective stashLabels)
    (u : AppendixB.DealerCoins T W m k) (i : Fin m) :
    let a := answers T W pub stashLabels layout q splits u.slots i (u.dpf i)
    StashDPF.plus a.1 a.2 = GetCorrect.bitAnswer (GetCorrect.hit q i) (pub.database (q i)) := by
  apply GetCorrect.epoch_lookup_rows T W (pub.label ∘ stashLabels) (fun _ _ h => good (pub.label_injective h)) layout pub.database q i
  · exact query_total pub stashLabels q splits u.slots i
  · intro; rfl
  · intro j; rw [global_total]; simp only [fetchedShares, GetCorrect.pair]; grind only

private theorem append_value (good : Function.Injective stashLabels)
    (u : AppendixB.DealerCoins T W m k) (i : Fin m) :
    let a := answers T W pub stashLabels layout q splits u.slots i (u.dpf i)
    let v := tagInputs pub dbLabels stashLabels q splits a i
    ArithmeticWire.selected v.flag v.stashTag v.stashDummy = pub.label (stashLabels (accessed q i)) := by
  dsimp only
  have h := congrArg StashDPF.Answer.flagTag (answer_ok T W pub stashLabels layout q splits good u i)
  have eq := GetCorrect.open_correct _ (pub.label ∘ stashLabels) q i
    (splits.stashTag i,splits.stashDummy i) (u.slots i).tags.2 (by
      exact h.trans (by cases GetCorrect.hit q i <;> rfl))
  simpa only [GetCorrect.openedLabel, ArithmeticWire.selectorReal, ArithmeticWire.selector_sum, tagInputs, queryShares, Function.comp_apply] using eq

theorem output_value (good : Function.Injective stashLabels)
    (u : AppendixB.DealerCoins T W m k) (i : Fin m) :
    let a := answers T W pub stashLabels layout q splits u.slots i (u.dpf i)
    ArithmeticWire.wordValue (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block)
      (fetchedShares pub layout q splits i) = pub.database (q i) := by
  dsimp only
  have flag := congrArg StashDPF.Answer.flagWord (answer_ok T W pub stashLabels layout q splits good u i)
  have block := congrArg StashDPF.Answer.block (answer_ok T W pub stashLabels layout q splits good u i)
  simp only [StashDPF.plus] at flag block
  simp only [ArithmeticWire.wordValue, ArithmeticWire.total, flag, block, fetchedShares, GetCorrect.pair]
  by_cases hf : firstAccess q i
  · rw [show GetCorrect.hit q i = false from decide_eq_false (fun n => n hf)]
    simp [GetCorrect.bitAnswer, accessed_of_first q i hf, shuffledBlock, layout.left_inv]; grind only
  · simp [GetCorrect.bitAnswer, GetCorrect.hit, hf]; grind only

def normalized (key : D) (C : Fin m → Bool) (u : AppendixB.DealerCoins T W m k) :=
  let tags : TagSetup.DealerView n m G D :=
    ⟨key,layout,TagSetup.physicalTable dbLabels layout,fun i => stashLabels (accessed q i)⟩
  AppendixB.dealerEpoch T W pub (disclose C q) tags u.slots
    (AppendixB.atCut T W 0 .dealer (fun i => pub.label (stashLabels (.inl (q i)))) u.dpf)

theorem raw_dealer_agrees (key : D) (C : Fin m → Bool) (good : Function.Injective stashLabels)
    (u : AppendixB.DealerCoins T W m k) :
    normalized T W pub dbLabels stashLabels layout q key C
      ((coupling T W pub stashLabels layout q splits).toFun u) =
    run T W pub dbLabels stashLabels layout q splits key C u := by
  apply Prod.ext
  · rfl
  funext i
  let x := queries pub stashLabels q splits u.slots i
  let rs := rows pub stashLabels layout q splits u.slots i
  let a := answers T W pub stashLabels layout q splits u.slots i (u.dpf i)
  let y := fetchedShares pub layout q splits i
  let v := tagInputs pub dbLabels stashLabels q splits a i
  let c := u.slots i
  dsimp only [normalized, run, AppendixB.dealerEpoch, coupling, Iso.trans, rotationsIso,
    masksIso, changeMask, rssIso, normRSS, Id.run, pure, bind, AppendixB.atCut,
    Nat.zero_sub, Prod.mk.injEq]
  simp only [rss_view, rss_pair]
  have mapped : (AppendixB.earlier i fun j =>
      (pub.label (stashLabels (accessed q j)), StashDPF.components .dealer
        (global (fetchedShares pub layout q splits j) (edges (u.slots j).rowRSS)))) =
      StashDPF.localRows .dealer rs := by
    simp only [rs, rows, AppendixB.earlier, StashDPF.localRows, List.map_map, Function.comp_def]
  rw [mapped, ← query_total pub stashLabels q splits u.slots i]
  simp only [Nat.zero_sub]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact dpf_agrees T W x rs (u.dpf i)
  have last := ArithmeticWire.dealer_agrees v c.tags (C i) (pub.encode (q i)) c.query
    (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block) y c.word c.maskedReply
  have ha := append_value T W pub dbLabels stashLabels layout q splits good u i
  have ho := output_value T W pub stashLabels layout q splits good u i
  change ArithmeticWire.selected v.flag v.stashTag v.stashDummy = _ at ha
  change ArithmeticWire.wordValue (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block) y = _ at ho
  rw [ha,ho] at last
  cases hc : C i <;> simpa [AppendixB.client,disclose,hc,firstReply,a,c,v,y] using last


structure SetupCoins (n m p w : Nat) where
  firstKey : Tag p
  firstBlocks : Addr n m → Word w
  firstDummies : Fin m → Tag p

/-- The dealer can replay all its outgoing preprocessing from its database
key, shuffle, the public blocks and its independent first-share coins.
No honest request or stash/padding key enters this replay. -/
def setupView (pub : Public n k w p G) (db : D → Tags.Table n m G) (keyValue : D → Tag p)
    (c : SetupCoins n m p w) (v : TagSetup.DealerView n m G D) :=
  (v.dbKey, v.layout, c, v.publicTags, GetCorrect.pair (keyValue v.dbKey) c.firstKey,
   fun a => GetCorrect.pair (shuffledBlock v.layout pub.database a) (c.firstBlocks a),
   fun i => GetCorrect.pair (pub.label (db v.dbKey (.inr i))) (c.firstDummies i))

/-- Attaching this view to both experiments is a deterministic postprocessing
of the proved dealer view, pointwise for each fixed auxiliary dealer tape. -/
theorem setup_agrees (db : D → Tags.Table n m G) (keyValue : D → Tag p)
    (key : D) (C : Fin m → Bool) (good : Function.Injective stashLabels)
    (c : SetupCoins n m p w) (u : AppendixB.DealerCoins T W m k) :
    let real := run T W pub (db key) stashLabels layout q splits key C u
    let sim := normalized T W pub (db key) stashLabels layout q key C
      ((coupling T W pub stashLabels layout q splits).toFun u)
    (setupView pub db keyValue c sim.1,sim) = (setupView pub db keyValue c real.1,real) := by
  dsimp only
  rw [raw_dealer_agrees T W pub (db key) stashLabels layout q splits key C good u]

end Shark.DealerEpoch
