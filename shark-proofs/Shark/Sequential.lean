import Shark.RawEpoch
import Shark.DealerEpoch

/-! The stash as a state machine. Slot `i` scans exactly the rows that earlier
    slots appended, where each appended row carries the tag those slots
    actually opened with their Beaver shares and the block actually fetched at
    the position found by looking that opened tag up in the public table.
    Nothing here consults the request history or a specification of which
    address ought to be read.

    On collision-free labels this execution coincides with the rows, opened
    tags, read positions and DPF answers that `RawEpoch.raw` and
    `DealerEpoch.run` are built from. -/
namespace Shark.Sequential
open StashDPF (Scheme Tag Word Row RSS)
open ArithmeticWire (Pair Triple TagTriples)

/-- What one `Get` consumes besides the stash: the Gold output sharings, the
    preprocessed dummy sharings, and the coins of its subprotocols. -/
structure Inputs (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) (n m : Nat) where
  query : RSS (Tag p)
  dbTag : Pair (Tag p)
  dbDummy : Pair (Tag p)
  stashTag : Pair (Tag p)
  stashDummy : Pair (Tag p)
  triples : TagTriples (Tag p)
  rotation : GetCorrect.RotationTape T W
  helper : Word w
  /-- Replicated sharing of the block shares read at a table position. A
      failed lookup reads nothing. -/
  fetch : Option (Addr n m) → RSS (Word w)

structure Step (n m p w : Nat) where
  answers : StashDPF.Answer p w × StashDPF.Answer p w
  read : Tag p
  append : Tag p
  position : Option (Addr n m)
  row : Row p w

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

/-- The value the two data servers reconstruct from their selector shares. -/
def openTag (f real dummy : Pair (Tag p)) (t : Triple (Tag p) × Triple (Tag p)) : Tag p :=
  ArithmeticWire.selectorShare .first f real dummy t +
    ArithmeticWire.selectorShare .second f real dummy t

def step (tags : Addr n m → Tag p) (x : Inputs T W n m) (stash : List (Row p w)) : Step n m p w :=
  let a := GetCorrect.lookup T W x.query stash x.rotation x.helper
  let flag := (a.1.flagTag, a.2.flagTag)
  let read := openTag flag x.dbTag x.dbDummy x.triples.1
  let append := openTag flag x.stashTag x.stashDummy x.triples.2
  let pos := TagSetup.lookup tags read
  ⟨a, read, append, pos, (append, x.fetch pos)⟩

/-- Run the epoch: the stash before slot `i` is what slots `j < i` appended. -/
def trace (tags : Addr n m → Tag p) (xs : Fin m → Inputs T W n m) (i : Fin m) : Step n m p w :=
  step T W tags (xs i) ((GetCorrect.prior i).attach.map fun j => (trace tags xs j.1).row)
termination_by i.val
decreasing_by exact (GetCorrect.mem_prior _ _).mp j.2

private theorem open_label (labels : Addr n m → Tag p) (q : Trace n m) (i : Fin m)
    (flag real dummy : Pair (Tag p)) (t : Triple (Tag p) × Triple (Tag p))
    (hf : ArithmeticWire.total flag = if GetCorrect.hit q i then 1 else 0)
    (hr : ArithmeticWire.total real = labels (.inl (q i)))
    (hd : ArithmeticWire.total dummy = labels (.inr i)) :
    openTag flag real dummy t = labels (accessed q i) := by
  have sum := ArithmeticWire.selector_sum .first flag real dummy t
  rw [openTag, show ArithmeticWire.selectorShare .second flag real dummy t =
    ArithmeticWire.selectorShare (ArithmeticWire.peer .first) flag real dummy t from rfl, sum,
    ArithmeticWire.selected_bit (GetCorrect.hit q i) _ _ _ hf, hr, hd]
  by_cases h : firstAccess q i
  · rw [accessed_of_first _ _ h,
      show GetCorrect.hit q i = false from decide_eq_false (fun n => n h)]; rfl
  · rw [accessed_of_repeat _ _ h,
      show GetCorrect.hit q i = true by simp [GetCorrect.hit, h]]; rfl

section Agreement
variable (dbL stashL : Addr n m → Tag p) (layout : Layout n m) (db : Fin n → Word w)
  (q : Trace n m) (xs : Fin m → Inputs T W n m)

/-- The row the ideal address schedule says slot `j` appends. -/
def specRow (j : Fin m) : Row p w :=
  (stashL (accessed q j), (xs j).fetch (some (layout.toFun (accessed q j))))

def spec (i : Fin m) : Step n m p w :=
  ⟨GetCorrect.lookup T W (xs i).query ((GetCorrect.prior i).map (specRow T W stashL layout q xs))
      (xs i).rotation (xs i).helper,
    dbL (accessed q i), stashL (accessed q i), some (layout.toFun (accessed q i)),
    specRow T W stashL layout q xs i⟩

/-- With distinct labels, running the stash forward opens the tag of a fresh
    real address on a first access and of this slot's dummy on a repeat,
    reads that row, and its two lookup answers add up to the hit indicator
    and the requested block. No step needed to be told which case applies. -/
theorem trace_spec (dinj : Function.Injective dbL) (sinj : Function.Injective stashL)
    (hq : ∀ i, StashDPF.total (xs i).query = stashL (.inl (q i)))
    (hdb : ∀ i, ArithmeticWire.total (xs i).dbTag = dbL (.inl (q i)))
    (hdd : ∀ i, ArithmeticWire.total (xs i).dbDummy = dbL (.inr i))
    (hst : ∀ i, ArithmeticWire.total (xs i).stashTag = stashL (.inl (q i)))
    (hsd : ∀ i, ArithmeticWire.total (xs i).stashDummy = stashL (.inr i))
    (hf : ∀ i pos, StashDPF.total ((xs i).fetch pos) = pos.elim 0 (shuffledBlock layout db))
    (i : Fin m) :
    trace T W (TagSetup.physicalTable dbL layout) xs i = spec T W dbL stashL layout q xs i ∧
    StashDPF.plus (spec T W dbL stashL layout q xs i).answers.1
        (spec T W dbL stashL layout q xs i).answers.2 =
      GetCorrect.bitAnswer (GetCorrect.hit q i) (db (q i)) := by
  have ans (i : Fin m) := GetCorrect.epoch_lookup_rows T W stashL sinj layout db q i (xs i).query
    (specRow T W stashL layout q xs) (hq i) (fun _ => rfl)
    (fun j => by simp only [specRow, hf, Option.elim]) (xs i).rotation (xs i).helper
  refine ⟨?_, ans i⟩
  induction i using (measure (fun j : Fin m => j.val)).wf.induction with
  | h i ih =>
    have stash : ((GetCorrect.prior i).attach.map fun j =>
        (trace T W (TagSetup.physicalTable dbL layout) xs j.1).row) =
        (GetCorrect.prior i).map (specRow T W stashL layout q xs) := by
      have pointwise : ((GetCorrect.prior i).attach.map fun j =>
          (trace T W (TagSetup.physicalTable dbL layout) xs j.1).row) =
          (GetCorrect.prior i).attach.map (fun j => specRow T W stashL layout q xs j.1) :=
        List.map_congr_left (fun j _ => by rw [ih j.1 ((GetCorrect.mem_prior _ _).mp j.2)]; rfl)
      rw [pointwise]
      calc _ = ((GetCorrect.prior i).attach.map Subtype.val).map (specRow T W stashL layout q xs) := by
              rw [List.map_map]; rfl
        _ = _ := by rw [List.attach_map_subtype_val]
    rw [trace, stash]
    have flagEq := congrArg StashDPF.Answer.flagTag (ans i)
    have flag : ArithmeticWire.total
        ((GetCorrect.lookup T W (xs i).query ((GetCorrect.prior i).map (specRow T W stashL layout q xs))
            (xs i).rotation (xs i).helper).1.flagTag,
         (GetCorrect.lookup T W (xs i).query ((GetCorrect.prior i).map (specRow T W stashL layout q xs))
            (xs i).rotation (xs i).helper).2.flagTag) = if GetCorrect.hit q i then 1 else 0 := by
      refine Eq.trans flagEq ?_
      cases GetCorrect.hit q i <;> rfl
    have r := open_label dbL q i _ (xs i).dbTag (xs i).dbDummy (xs i).triples.1 flag (hdb i) (hdd i)
    have a := open_label stashL q i _ (xs i).stashTag (xs i).stashDummy (xs i).triples.2 flag (hst i) (hsd i)
    simp only [step, spec, specRow, r, a, TagSetup.lookup_correct dbL dinj layout]

end Agreement
end Shark.Sequential

/-! ### The data servers' modeled run is this execution -/
namespace Shark.RawEpoch
open StashDPF (Scheme Tag Word)

variable [DecidableEq G] (f : Fixed n m k p w G)
variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

/-- Slot inputs read off a raw tape, in the observed server's coordinates. -/
def seqInputs (s : Side) (t : Tape T W n m k) (i : Fin m) : Sequential.Inputs T W n m where
  query := qparts f s t.1.1 i
  dbTag := sharing s (f.pub.label (f.tables.1.1 (.inl (f.trace i)))) (t.1.1.1.slot i).dbTag
  dbDummy := sharing s (f.pub.label (f.tables.1.1 (.inr i))) (t.1.1.1.setup.dbDummy i)
  stashTag := queryPair f s t.1.1.1 i
  stashDummy := sharing s (f.pub.label (f.tables.1.2 (.inr i))) (t.1.1.1.setup.stashDummy i)
  triples := (t.2 i).1
  rotation := (t.1.2 i).1
  helper := (t.1.2 i).2
  fetch := fun pos => parts (sharing s (pos.elim 0 (shuffledBlock f.tables.2 f.pub.database))
    (pos.elim 0 t.1.1.1.setup.blocks)) (t.1.1.2 i).2

theorem requests_eq (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (i : Fin m) : (tags f).requests i =
      (f.tables.1.1 (accessed f.trace i), some (f.tables.2.toFun (accessed f.trace i)),
        f.tables.1.2 (accessed f.trace i)) := by
  simp [tags, TagSetup.dataReal, TagSetup.selected_eq _ si, TagSetup.lookup_correct _ di]

/-- The public tag list a data server searches, as field elements. -/
def tagList : Addr n m → Tag p :=
  TagSetup.physicalTable (fun a => f.pub.label (f.tables.1.1 a)) f.tables.2

/-- On collision-free keys, the stash a data server scans in `raw`, the tags
    announced as opened, the table row read and the lookup answers that feed
    its Beaver gates are those of the sequential execution on the same tape. -/
theorem sequential (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) (t : Tape T W n m k) (i : Fin m) :
    let r := Sequential.trace T W (tagList f) (seqInputs f T W s t) i
    r.row = rparts f s t.1.1 i ∧
    r.read = f.pub.label ((tags f).requests i).1 ∧
    r.append = f.pub.label ((tags f).requests i).2.2 ∧
    r.position = ((tags f).requests i).2.1 ∧
    r.answers = answers f T W s t.1.1 i (t.1.2 i) := by
  let dbL : Addr n m → Tag p := fun a => f.pub.label (f.tables.1.1 a)
  let stashL : Addr n m → Tag p := fun a => f.pub.label (f.tables.1.2 a)
  have h := (Sequential.trace_spec T W dbL stashL f.tables.2 f.pub.database f.trace
    (seqInputs f T W s t) (fun _ _ e => di (f.pub.label_injective e))
    (fun _ _ e => si (f.pub.label_injective e))
    (fun j => by simp [seqInputs, qparts, parts_total, queryPair, wanted, stashL])
    (fun j => by simp [seqInputs, dbL]) (fun j => by simp [seqInputs, dbL])
    (fun j => by simp [seqInputs, queryPair, wanted, stashL]) (fun j => by simp [seqInputs, stashL])
    (fun j pos => by simp [seqInputs, parts_total]) i).1
  have rows (j : Fin m) : Sequential.specRow T W stashL f.tables.2 f.trace (seqInputs f T W s t) j =
      rparts f s t.1.1 j := by
    simp only [Sequential.specRow, rparts, payloadPair, stored, ownWord, requests_eq f di si,
      seqInputs, stashL, Option.elim]
  have prev : (GetCorrect.prior i).map (Sequential.specRow T W stashL f.tables.2 f.trace
      (seqInputs f T W s t)) = prevRows f s t.1.1 i := by
    simp only [prevRows, AppendixB.earlier]
    exact List.map_congr_left (fun j _ => rows j)
  dsimp only
  rw [show tagList f = TagSetup.physicalTable dbL f.tables.2 from rfl, h]
  refine ⟨rows i, ?_, ?_, ?_, ?_⟩
  · simp only [Sequential.spec, requests_eq f di si, dbL]
  · simp only [Sequential.spec, requests_eq f di si, stashL]
  · simp only [Sequential.spec, requests_eq f di si]
  · simp only [Sequential.spec, answers, prev]
    rfl

/-- The two selector shares shown in the modeled view add up to the tags the
    sequential execution opened. -/
theorem opened_shares (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Side) (t : Tape T W n m k) (i : Fin m) :
    let r := Sequential.trace T W (tagList f) (seqInputs f T W s t) i
    let v := (raw f T W s t).2.2 i
    v.dbSelector.sentShare + v.dbSelector.peerShare = r.read ∧
    v.stashSelector.sentShare + v.stashSelector.peerShare = r.append := by
  have h := sequential f T W di si s t i
  have ax := aux_eq f T W di si s t.1.1 i (t.1.2 i)
  have rd := congrArg RawSlot.DataLocal.openedDB ax
  have ap := congrArg RawSlot.DataLocal.openedAppend ax
  dsimp only at h ⊢
  rw [h.2.1, h.2.2.1]
  constructor
  · refine Eq.trans ?_ rd.symm
    exact ArithmeticWire.selector_sum s _ _ _ _
  · refine Eq.trans ?_ ap.symm
    exact ArithmeticWire.selector_sum s _ _ _ _

end Shark.RawEpoch

/-! ### The shuffler's modeled run is the same execution -/
namespace Shark.DealerEpoch
open StashDPF (Scheme Tag Word)
open AppendixB (Public)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
variable {G : Type} (pub : Public n k w p G) (dbLabels stashLabels : Addr n m → G)
    (layout : Layout n m) (q : Trace n m) (splits : Splits n m p w)

/-- The same slot inputs, written in the shuffler's coordinates. -/
def seqInputs (u : AppendixB.DealerCoins T W m k) (i : Fin m) : Sequential.Inputs T W n m where
  query := queries pub stashLabels q splits u.slots i
  dbTag := GetCorrect.pair (pub.label (dbLabels (.inl (q i)))) (splits.dbTag i)
  dbDummy := GetCorrect.pair (pub.label (dbLabels (.inr i))) (splits.dbDummy i)
  stashTag := queryShares pub stashLabels q splits i
  stashDummy := GetCorrect.pair (pub.label (stashLabels (.inr i))) (splits.stashDummy i)
  triples := (u.slots i).tags
  rotation := GetCorrect.rotationCoins T W .dealer (u.dpf i).1
  helper := (u.dpf i).2
  fetch := fun pos => global (GetCorrect.pair (pos.elim 0 (shuffledBlock layout pub.database))
    (pos.elim 0 splits.dbBlocks)) (edges (u.slots i).rowRSS)

private theorem pair_total {R : Type} [Lean.Grind.CommRing R] (v pad : R) :
    ArithmeticWire.total (GetCorrect.pair v pad) = v := by
  simp only [GetCorrect.pair, ArithmeticWire.total]; grind only

/-- `DealerEpoch.run` takes its stash rows and appended tags from the request
    history. On collision-free keys they are what the sequential execution
    produces from the shuffler's own tape. -/
theorem sequential (dgood : Function.Injective dbLabels) (good : Function.Injective stashLabels)
    (u : AppendixB.DealerCoins T W m k) (i : Fin m) :
    let run := Sequential.trace T W
      (TagSetup.physicalTable (fun a => pub.label (dbLabels a)) layout)
      (seqInputs T W pub dbLabels stashLabels layout q splits u)
    (run i).append = pub.label (stashLabels (accessed q i)) ∧
    (run i).position = some (layout.toFun (accessed q i)) ∧
    (GetCorrect.prior i).map (fun j => (run j).row) = rows pub stashLabels layout q splits u.slots i ∧
    (run i).answers = answers T W pub stashLabels layout q splits u.slots i (u.dpf i) := by
  let dbL : Addr n m → Tag p := fun a => pub.label (dbLabels a)
  let stashL : Addr n m → Tag p := fun a => pub.label (stashLabels a)
  have h (j : Fin m) := (Sequential.trace_spec T W dbL stashL layout pub.database q
    (seqInputs T W pub dbLabels stashLabels layout q splits u)
    (fun _ _ e => dgood (pub.label_injective e)) (fun _ _ e => good (pub.label_injective e))
    (fun j => query_total pub stashLabels q splits u.slots j)
    (fun j => pair_total _ _) (fun j => pair_total _ _)
    (fun j => pair_total _ _) (fun j => pair_total _ _)
    (fun j pos => by
      simp only [seqInputs, global_total]
      exact pair_total _ _) j).1
  have prev : (GetCorrect.prior i).map (Sequential.specRow T W stashL layout q
      (seqInputs T W pub dbLabels stashLabels layout q splits u)) =
      rows pub stashLabels layout q splits u.slots i := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show TagSetup.physicalTable (fun a => pub.label (dbLabels a)) layout =
      TagSetup.physicalTable dbL layout from rfl, h i]; rfl
  · rw [show TagSetup.physicalTable (fun a => pub.label (dbLabels a)) layout =
      TagSetup.physicalTable dbL layout from rfl, h i]; rfl
  · rw [← prev]
    exact List.map_congr_left (fun j _ => by
      rw [show TagSetup.physicalTable (fun a => pub.label (dbLabels a)) layout =
        TagSetup.physicalTable dbL layout from rfl, h j]; rfl)
  · rw [show TagSetup.physicalTable (fun a => pub.label (dbLabels a)) layout =
      TagSetup.physicalTable dbL layout from rfl, h i]
    simp only [Sequential.spec, answers, prev]
    rfl

end Shark.DealerEpoch
