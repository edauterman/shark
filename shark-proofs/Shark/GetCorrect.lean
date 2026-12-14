import Shark.StashDPF
import Shark.TagSetup
import Shark.ArithmeticWire

namespace Shark.GetCorrect
open StashDPF

/-- Two random components and the determined third component of an RSS word. -/
def split3 [Add X] [Sub X] (value : X) (s : X × X) : RSS X
  | .dealer => s.1 | .one => s.2 | .two => value - (s.1+s.2)

@[simp] theorem split_tag (x : Tag p) (s : Tag p × Tag p) : total (split3 x s) = x := by
  simp only [total,split3]; grind only
@[simp] theorem split_word (x : Word w) (s : Word w × Word w) : total (split3 x s) = x := by
  simp only [total,split3]; grind only

abbrev RotationTape (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) :=
  Party → (Tag p × Tag p) × Seeds T W

def rotation (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (query : RSS (Tag p)) (rows : List (Row p w)) (coins : RotationTape T W) (g : Party) :=
  let (masks,seeds) := coins g
  let msgs := incoming g query masks
  let key := keys T W (msgs.1+msgs.2) seeds
  let r := masks.1+masks.2
  (evaluate T W .left key.1 r (rowSlice g rows),
   evaluate T W .right key.2 r (rowSlice g rows))

/-- Execute all three masked point-function scans. Each pair of evaluators
uses the same physical RSS component of each row. -/
def lookup (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (query : RSS (Tag p)) (rows : List (Row p w)) (coins : RotationTape T W) (h : Word w) :=
  combine (rotation T W query rows coins) h

theorem lookup_correct (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (query : RSS (Tag p)) (rows : List (Row p w)) (coins : RotationTape T W) (h : Word w) :
    plus (lookup T W query rows coins h).1 (lookup T W query rows coins h).2 =
      expected (total query) (clearRows rows) := by
  apply combine_correct
  intro g
  simp only [rotation, incoming_target]
  apply rotation_correct

/-- Reorder all rotation coins by the corrupt party's generator/left/right
roles. The right evaluator sends its mask second in the global ordering. -/
def partyCoins (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (s : Party) (coins : RotationTape T W) : Front T W × ((j : Lane) → j.Coin T W) :=
  let front := { genPair := (coins s).1, genSeed := (coins s).2,
                 leftMasks := (coins s.prev).1,
                 rightMasks := ((coins s.next).1.2, (coins s.next).1.1) : Front T W }
  let seeds : (j : Lane) → j.Coin T W
    | .leftTag => (coins s.prev).2.1 | .leftWord => (coins s.prev).2.2
    | .rightTag => (coins s.next).2.1 | .rightWord => (coins s.next).2.2
  (front,seeds)

def rotationCoins (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (s : Party) (z : Front T W × ((j : Lane) → j.Coin T W)) : RotationTape T W := fun g =>
  if g = s then (z.1.genPair,z.1.genSeed)
  else if g = s.prev then (z.1.leftMasks,(z.2 .leftTag,z.2 .leftWord))
  else ((z.1.rightMasks.2,z.1.rightMasks.1), (z.2 .rightTag,z.2 .rightWord))

def partyCoinIso (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (s : Party) : Iso (RotationTape T W) (Front T W × ((j : Lane) → j.Coin T W)) where
  toFun := partyCoins T W s
  invFun := rotationCoins T W s
  left_inv c := by funext g; cases s <;> cases g <;> rfl
  right_inv z := by
    rcases z with ⟨f,seed⟩
    apply Prod.ext
    · cases s <;> rfl
    · funext j; cases s <;> cases j <;> rfl

/-- The two dealer terms used in the wire simulator's real-side handoff
are its actual local components in the two evaluator rotations. -/
def helperWords (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (s : Party) (query : RSS (Tag p)) (rows : List (Row p w))
    (z : Front T W × ((j : Lane) → j.Coin T W)) : Word w × Word w :=
  let r := rotation T W query rows (rotationCoins T W s z)
  ((r .two).1.block,(r .one).2.block)

private theorem left_rotation (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (s : Party) (q : RSS (Tag p)) (rows : List (Row p w)) (coins : RotationTape T W) :
    let c := partyCoins T W s coins
    let k := fun j => receiveKey T W j (maskedPoint T W (total q) c.1 j) (c.2 j)
    let l := evalView T W .left ((components s q).1+(components s q).2) c.1.leftMasks
      (k .leftTag,k .leftWord) ((localRows s rows).map fun (l,a,_) => (l,a))
    l.result = (rotation T W q rows coins s.prev).1 := by
  simp [partyCoins, maskedPoint, evalView, receiveKey, localRows, rotation, incoming_target,
    keys, rowSlice, components, List.map_map, Function.comp_def]

private theorem right_rotation (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (s : Party) (q : RSS (Tag p)) (rows : List (Row p w)) (coins : RotationTape T W) :
    let c := partyCoins T W s coins
    let k := fun j => receiveKey T W j (maskedPoint T W (total q) c.1 j) (c.2 j)
    let r := evalView T W .right (components s q).1 c.1.rightMasks
      (k .rightTag,k .rightWord) ((localRows s rows).map fun (l,_,b) => (l,b))
    r.result = (rotation T W q rows coins s.next).2 := by
  have swap : (coins s.next).1.2 + (coins s.next).1.1 = (coins s.next).1.1 + (coins s.next).1.2 := by grind only
  simp [partyCoins, maskedPoint, evalView, receiveKey, localRows, rotation, incoming_target,
    keys, rowSlice, components, List.map_map, Function.comp_def, swap]

/-- The shares consumed by the downstream arithmetic are exactly the
ones visible in the corresponding real wire projection, on the same coins. -/
theorem role_output (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (s : Party) (q : RSS (Tag p)) (rows : List (Row p w)) (coins : RotationTape T W) (h : Word w) :
    (real T W s q rows (helperWords T W s q rows) (partyCoins T W s coins,h)).output =
      match s with
      | .dealer => none
      | .one => some (lookup T W q rows coins h).1
      | .two => some (lookup T W q rows coins h).2 := by
  have l := left_rotation T W s q rows coins
  have r := right_rotation T W s q rows coins
  have restored := (partyCoinIso T W s).left_inv coins
  change rotationCoins T W s (partyCoins T W s coins) = coins at restored
  cases s <;> simp only [real, project, helperWords, restored, lookup, combine, transfers, l, r,
    Party.prev, Party.next]

def prior (i : Fin m) := (List.finRange m).filter (fun j => decide (j < i))
@[simp] theorem mem_prior (j i : Fin m) : j ∈ prior i ↔ j < i := by simp [prior]

def hit (q : Trace n m) (i : Fin m) := decide (¬firstAccess q i)

def row (labels : Addr n m → Tag p) (perm : Layout n m) (db : Fin n → Word w)
    (q : Trace n m) (pads : Fin m → Word w × Word w) (j : Fin m) : Row p w :=
  let a := TagSetup.selected labels q j
  (labels a, split3 (shuffledBlock perm db (perm.toFun a)) (pads j))

def bitAnswer (yes : Bool) (x : Word w) : Answer p w :=
  if yes then ⟨1,1,x⟩ else ⟨0,0,0⟩

private theorem distinct_scan (target : Tag p) (b : Word w) (rows : List (Tag p × Word w))
    (nodup : (rows.map Prod.fst).Nodup)
    (value : ∀ r ∈ rows, r.1 = target → r.2 = b) :
    expected target rows = bitAnswer (rows.any (fun r => r.1 == target)) b := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨label,x⟩
    have ns := List.nodup_cons.mp nodup
    have eqTail := ih ns.2 (fun r hr => value r (List.mem_cons_of_mem _ hr))
    change plus _ (expected target tail) = _
    rw [eqTail]
    by_cases eq : label=target
    · subst label
      have absent : tail.any (fun r => r.1 == target) = false := by
        apply List.any_eq_false.mpr
        intro r hr ht
        apply ns.1
        exact List.mem_map.mpr ⟨r,hr,by simpa using ht⟩
      have word : x = b := value (target,x) (by simp) rfl
      simp [plus, bitAnswer, absent, word]
    · cases anyTail : tail.any (fun r => r.1 == target) <;>
        simp [plus, bitAnswer, eq, anyTail]

private def clearRow (labels : Addr n m → Tag p) (perm : Layout n m) (db : Fin n → Word w)
    (q : Trace n m) (j : Fin m) :=
  let a := TagSetup.selected labels q j
  (labels a, shuffledBlock perm db (perm.toFun a))

theorem epoch_lookup (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (labels : Addr n m → Tag p) (inj : Function.Injective labels)
    (perm : Layout n m) (db : Fin n → Word w) (q : Trace n m) (i : Fin m)
    (pads : Fin m → Word w × Word w) (queryPads : Tag p × Tag p)
    (coins : RotationTape T W) (helper : Word w) :
    let outs := lookup T W (split3 (labels (.inl (q i))) queryPads)
      ((prior i).map (row labels perm db q pads)) coins helper
    plus outs.1 outs.2 = bitAnswer (hit q i) (db (q i)) := by
  dsimp only
  rw [lookup_correct, split_tag]
  have cls : clearRows ((prior i).map (row labels perm db q pads)) =
      (prior i).map (clearRow labels perm db q) := by
    simp [clearRows, row, clearRow, List.map_map, Function.comp_def]
  rw [cls]
  let rows := (prior i).map (clearRow labels perm db q)
  have uq : Function.Injective (fun j => labels (TagSetup.selected labels q j)) := by
    intro a b eq
    apply accessed_injective q
    simpa only [TagSetup.selected_eq labels inj] using inj eq
  have nd : (rows.map Prod.fst).Nodup := by
    simp only [rows, clearRow, List.map_map, Function.comp_def]
    exact ((List.nodup_finRange m).filter _).map _ (fun _ _ h heq => h (uq heq))
  have val : ∀ r ∈ rows, r.1 = labels (.inl (q i)) → r.2 = db (q i) := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    intro eq
    have addr := inj eq
    simp [clearRow, addr, shuffledBlock, perm.left_inv]
  have anyTag : rows.any (fun r => r.1 == labels (.inl (q i))) = hit q i := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, hit, decide_eq_true_eq]
    constructor
    · rintro ⟨r,hr,eq⟩ first
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      have addr : TagSetup.selected labels q j = .inl (q i) := inj (by simpa [clearRow] using eq)
      rw [TagSetup.selected_eq labels inj] at addr
      obtain ⟨k,hk,hq⟩ := (accessed_real_before_iff q i).mp ⟨j,(mem_prior j i).mp hj,addr⟩
      exact first k hk hq
    · intro repeatAccess
      have prev : ∃ j, j<i ∧ q j=q i := by
        apply Classical.byContradiction
        intro none
        exact repeatAccess (fun j hj same => none ⟨j,hj,same⟩)
      obtain ⟨j,hj,addr⟩ := (accessed_real_before_iff q i).mpr prev
      exact ⟨_,List.mem_map.mpr ⟨j,(mem_prior j i).mpr hj,rfl⟩,
        by simp [clearRow, TagSetup.selected_eq labels inj,addr]⟩
  exact (distinct_scan _ _ _ nd val).trans (congrArg (fun h => bitAnswer h (db (q i))) anyTag)


private theorem tag_split_eta (x : RSS (Tag p)) :
    split3 (total x) (x .dealer,x .one) = x := by
  funext s; cases s <;> simp only [split3,total] <;> grind only

private theorem word_split_eta (x : RSS (Word w)) :
    split3 (total x) (x .dealer,x .one) = x := by
  funext s; cases s <;> simp only [split3,total] <;> grind only

/-- Same epoch correctness statement for the *actual* RSS pieces handed off
by a sharing conversion. It suffices that the pieces reconstruct correctly. -/
theorem epoch_lookup_rows (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (labels : Addr n m → Tag p) (inj : Function.Injective labels)
    (perm : Layout n m) (db : Fin n → Word w) (q : Trace n m) (i : Fin m)
    (query : RSS (Tag p)) (rows : Fin m → Row p w)
    (hq : total query = labels (.inl (q i)))
    (hl : ∀ j, (rows j).1 = labels (accessed q j))
    (hb : ∀ j, total (rows j).2 = shuffledBlock perm db (perm.toFun (accessed q j)))
    (coins : RotationTape T W) (helper : Word w) :
    let outs := lookup T W query ((prior i).map rows) coins helper
    plus outs.1 outs.2 = bitAnswer (hit q i) (db (q i)) := by
  let pads := fun j => ((rows j).2 .dealer,(rows j).2 .one)
  have hrow : row labels perm db q pads = rows := by
    funext j
    apply Prod.ext
    · simp [row, TagSetup.selected_eq labels inj, hl]
    · simp only [row, pads, TagSetup.selected_eq labels inj, ← hb j, word_split_eta]
  have h := epoch_lookup T W labels inj perm db q i pads (query .dealer,query .one) coins helper
  simpa only [hrow, ← hq, tag_split_eta] using h

def pair [Sub X] (v pad : X) := (pad, v-pad)

def openedLabel (answer : Answer p w × Answer p w) (label : Addr n m → Tag p)
    (q : Trace n m) (i : Fin m) (pads : Tag p × Tag p)
    (triples : ArithmeticWire.Triple (Tag p) × ArithmeticWire.Triple (Tag p)) : Tag p :=
  let f := (answer.1.flagTag, answer.2.flagTag)
  let s := ArithmeticWire.selectorReal .first f (pair (label (.inl (q i))) pads.1)
    (pair (label (.inr i)) pads.2) triples
  s.sentShare+s.peerShare

theorem open_correct (answer : Answer p w × Answer p w) (labels : Addr n m → Tag p)
    (q : Trace n m) (i : Fin m) (pads : Tag p × Tag p)
    (triples : ArithmeticWire.Triple (Tag p) × ArithmeticWire.Triple (Tag p))
    (h : (plus answer.1 answer.2).flagTag = if hit q i then 1 else 0) :
    openedLabel answer labels q i pads triples = labels (accessed q i) := by
  unfold openedLabel ArithmeticWire.selectorReal
  have hf : ArithmeticWire.total (answer.1.flagTag, answer.2.flagTag) = if hit q i then 1 else 0 := h
  simp only [ArithmeticWire.selector_sum, ArithmeticWire.selected_bit (hit q i) _ _ _ hf]
  by_cases first : firstAccess q i
  · rw [accessed_of_first q i first]
    simp only [hit, ArithmeticWire.total, pair]
    grind only
  · rw [accessed_of_repeat q i first]
    simp only [hit, first, not_false_eq_true, decide_true, ↓reduceIte, ArithmeticWire.total, pair]
    grind only

structure Finish (n m p w : Nat) where
  openedRead : Tag p
  appendedLabel : Tag p
  position : Option (Addr n m)
  replies : Option (Word w × Word w)

/-- Continue with the actual tag openings, physical lookup, one Beaver
block selector and the pairwise final word mask. A missing table entry
causes the returned replies to be absent. -/
def finish (answer : Answer p w × Answer p w) (dbLabels stashLabels : Addr n m → Tag p)
    (perm : Layout n m) (db : Fin n → Word w) (q : Trace n m) (i : Fin m)
    (pads : (Tag p × Tag p) × (Tag p × Tag p)) (tags : ArithmeticWire.TagTriples (Tag p))
    (tablePads : Addr n m → Word w) (word : ArithmeticWire.Triple (Word w)) (mask : Word w) :
    Finish n m p w :=
  let read := openedLabel answer dbLabels q i pads.1 tags.1
  let append := openedLabel answer stashLabels q i pads.2 tags.2
  let pos := TagSetup.lookup (TagSetup.physicalTable dbLabels perm) read
  ⟨read, append, pos, pos.map fun a =>
    Beaver.masked (ArithmeticWire.rawWord (answer.1.flagWord,answer.2.flagWord)
      (answer.1.block,answer.2.block) (pair (shuffledBlock perm db a) (tablePads a)) word) mask⟩

private theorem finish_of_scan (answer : Answer p w × Answer p w)
    (dbLabels stashLabels : Addr n m → Tag p) (dinj : Function.Injective dbLabels)
    (perm : Layout n m) (db : Fin n → Word w) (q : Trace n m) (i : Fin m)
    (pads : (Tag p × Tag p) × (Tag p × Tag p)) (tags : ArithmeticWire.TagTriples (Tag p))
    (tablePads : Addr n m → Word w) (word : ArithmeticWire.Triple (Word w)) (mask : Word w)
    (ok : plus answer.1 answer.2 = bitAnswer (hit q i) (db (q i))) :
    let r := finish answer dbLabels stashLabels perm db q i pads tags tablePads word mask
    r.openedRead = dbLabels (accessed q i) ∧ r.appendedLabel = stashLabels (accessed q i) ∧
    r.position = some (perm.toFun (accessed q i)) ∧ r.replies.map Beaver.reconstruct = some (db (q i)) := by
  have hf : (plus answer.1 answer.2).flagTag = if hit q i then 1 else 0 := by
    rw [ok]; cases hit q i <;> rfl
  have hw : ArithmeticWire.total (answer.1.flagWord, answer.2.flagWord) =
      if hit q i then 1 else 0 := by
    change (plus answer.1 answer.2).flagWord = _
    rw [ok]; cases hit q i <;> rfl
  have hs : ArithmeticWire.total (answer.1.block, answer.2.block) =
      if hit q i then db (q i) else 0 := by
    change (plus answer.1 answer.2).block = _
    rw [ok]; cases hit q i <;> rfl
  simp only [finish, open_correct _ _ _ _ _ _ hf, TagSetup.lookup_correct dbLabels dinj,
    Option.map_some, Beaver.masked_correct, true_and, Option.some.injEq]
  rw [show Beaver.reconstruct = @ArithmeticWire.total (Word w) _ by rfl,
    ArithmeticWire.word_correct, ArithmeticWire.word_selected (hit q i) _ _ _ hw, hs]
  by_cases f : firstAccess q i <;>
    simp [hit, f, accessed, shuffledBlock, perm.left_inv, ArithmeticWire.total, pair] <;> grind only

/-- Word-level correctness of each slot of any finite refresh epoch, for every
choice of the actual protocol coins. The rows consumed by the three DPF scans
are precisely the earlier opened labels and RSS encodings of the earlier
physical table reads. Both label pools must be injective for this execution. -/
theorem get_correct (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (dbLabels stashLabels : Addr n m → Tag p)
    (dinj : Function.Injective dbLabels) (sinj : Function.Injective stashLabels)
    (perm : Layout n m) (db : Fin n → Word w) (q : Trace n m) (i : Fin m)
    (rowPads : Fin m → Word w × Word w) (queryPads : Tag p × Tag p)
    (rot : RotationTape T W) (helper : Word w)
    (pads : (Tag p × Tag p) × (Tag p × Tag p)) (tags : ArithmeticWire.TagTriples (Tag p))
    (tablePads : Addr n m → Word w) (word : ArithmeticWire.Triple (Word w)) (mask : Word w) :
    let a := lookup T W (split3 (stashLabels (.inl (q i))) queryPads)
      ((prior i).map (row stashLabels perm db q rowPads)) rot helper
    let r := finish a dbLabels stashLabels perm db q i pads tags tablePads word mask
    r.openedRead = dbLabels (accessed q i) ∧ r.appendedLabel = stashLabels (accessed q i) ∧
    r.position = some (perm.toFun (accessed q i)) ∧ r.replies.map Beaver.reconstruct = some (db (q i)) :=
  finish_of_scan _ _ _ dinj _ _ _ _ _ _ _ _ _
    (epoch_lookup T W stashLabels sinj perm db q i rowPads queryPads rot helper)

end Shark.GetCorrect
