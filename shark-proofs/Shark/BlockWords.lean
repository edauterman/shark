import Shark.GetCorrect

/-! A fixed-width block contains `d` words. The query, labels, both masked
points, DPF keys, and lookup flags are shared across all coordinates. Only
the payload sharings, helper resharing, arithmetic triples and final response
masks have separate word coordinates. -/
namespace Shark.BlockWords
open StashDPF

abbrev Block (d w : Nat) := Fin d → Word w
abbrev Rows (d p w : Nat) := List (Tag p × RSS (Block d w))

def laneRows (rows : Rows d p w) (j : Fin d) : List (Row p w) :=
  rows.map fun (label,x) => (label,fun g => x g j)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

abbrev Core := Front T W × ((l : Lane) → l.Coin T W)
abbrev Tape (d : Nat) := Core T W × Block d w
abbrev Joint (d : Nat) := Fin d → WireView T W

def narrow (t : Tape T W d) (j : Fin d) : LookupTape T W := (t.1, t.2 j)

def real (s : Party) (q : RSS (Tag p)) (rows : Rows d p w)
    (ds : Fin d → Core T W → Word w × Word w) (t : Tape T W d) : Joint T W d :=
  fun j => StashDPF.real T W s q (laneRows rows j) (ds j) (narrow T W t j)

abbrev LocalRows (d p w : Nat) := List (Tag p × (Block d w × Block d w))
def localRows (s : Party) (rows : Rows d p w) : LocalRows d p w :=
  rows.map fun (l,x) => (l,components s x)
def localLane (rows : LocalRows d p w) (j : Fin d) : List (LocalRow p w) :=
  rows.map fun (l,a,b) => (l,a j,b j)

theorem localRows_agree (s : Party) (rows : Rows d p w) (j : Fin d) :
    localLane (localRows s rows) j = StashDPF.localRows s (laneRows rows j) := by
  simp [localLane,localRows,StashDPF.localRows,laneRows,components,List.map_map,Function.comp_def]

def simulate (s : Party) (q : Tag p × Tag p) (rows : LocalRows d p w) (t : Tape T W d) : Joint T W d :=
  fun j => StashDPF.simulate T W s q (localLane rows j) (narrow T W t j)

def hybrid (i : Nat) (s : Party) (q : Tag p × Tag p) (rows : LocalRows d p w)
    (target : Tag p) (t : Tape T W d) : Joint T W d :=
  fun j => StashDPF.hybrid T W i s q (localLane rows j) target (narrow T W t j)

private def shiftGen (s : Party) (q : RSS (Tag p)) : Iso (Core T W) (Core T W) where
  toFun c := ({c.1 with genPair := (generatorIso s q).toFun c.1.genPair},c.2)
  invFun c := ({c.1 with genPair := (generatorIso s q).invFun c.1.genPair},c.2)
  left_inv c := by simp only [Iso.left_inv]
  right_inv c := by simp only [Iso.right_inv]

private def fiber (e : Iso A A) (f : A → Iso B B) : Iso (A × B) (A × B) where
  toFun x := (e.toFun x.1, (f x.1).toFun x.2)
  invFun y := (e.invFun y.1, (f (e.invFun y.1)).invFun y.2)
  left_inv x := by simp only [e.left_inv,Iso.left_inv]
  right_inv x := by simp only [e.right_inv,Iso.right_inv]

theorem joint_normalizes (s : Party) (q : RSS (Tag p)) (rows : Rows d p w)
    (ds : Fin d → Core T W → Word w × Word w) :
    UniformEquivalent (real T W s q rows ds)
      (hybrid T W 0 s (components s q) (localRows s rows) (total q)) := by
  let changes := fun c => Iso.pi fun j => match s with
    | .dealer => Iso.refl (Word w)
    | .one => transferIso .left (ds j c).1 (ds j c).2
    | .two => transferIso .right (ds j c).1 (ds j c).2
  refine ⟨fiber (shiftGen T W s q) changes, ?_⟩
  intro t
  funext j
  simp only [hybrid, real, localRows_agree, narrow]
  cases s <;> rfl

/-- Exactly one challenge key is supplied, and every coordinate uses it. The
other three seeds and common generator transcript are available to the
reduction; the challenged generator's seed is absent from its interface. -/
def continuation (l : Lane) (s : Party) (q : Tag p × Tag p) (rows : LocalRows d p w)
    (target : Tag p) (f : Front T W) (h : Block d w)
    (others : (a : Lane) → a ≠ l → a.Coin T W) (key : l.Key T W) : Joint T W d :=
  fun j => continueChallenge T W l s q (localLane rows j) target f (h j) others key

def challenge (l : Lane) (dummy : Bool) (s : Party) (q : Tag p × Tag p)
    (rows : LocalRows d p w) (target : Tag p) (t : Tape T W d) : Joint T W d :=
  let point := if dummy then 0 else maskedPoint T W target t.1.1 l
  continuation T W l s q rows target t.1.1 t.2 (fun a _ => t.1.2 a)
    (receiveKey T W l point (t.1.2 l))

theorem challenge_agrees (l : Lane) (dummy : Bool) (s : Party) (q : Tag p × Tag p)
    (rows : LocalRows d p w) (target : Tag p) :
    challenge T W l dummy s q rows target = hybrid T W (l.ord+dummy.toNat) s q rows target := by
  funext t j
  change StashDPF.challenge T W l dummy s q (localLane rows j) target (narrow T W t j) = _
  cases dummy
  · rw [challenge_old]; rfl
  · rw [challenge_new]; rfl

/-- An observer tests all words jointly. The number of single-key DPF
transitions is four regardless of block width. The common denominator
for the displayed event counts is the size of the block tape enumeration. -/
theorem joint_privacy (e : NonemptyEnumeration (Tape T W d)) (s : Party)
    (q : RSS (Tag p)) (rows : Rows d p w) (ds : Fin d → Core T W → Word w × Word w)
    (o : Joint T W d → Bool) :
    let challengeAt := fun l b => challenge T W l b s (components s q) (localRows s rows) (total q)
    let loss := fun l => gap e (challengeAt l false) (challengeAt l true) o
    gap e (real T W s q rows ds) (simulate T W s (components s q) (localRows s rows)) o ≤
      loss .leftTag + loss .leftWord + loss .rightTag + loss .rightWord := by
  let H i := hybrid T W i s (components s q) (localRows s rows) (total q)
  have beginEq := (joint_normalizes T W s q rows ds).eventCount_eq
    e.tapes e.tapes e.nodup e.nodup e.complete e.complete o
  have endEq : simulate T W s (components s q) (localRows s rows) = H 4 :=
    funext fun t => funext fun j => (hybrid_four T W _ _ _ (total q) (narrow T W t j)).symm
  simp only [gap,challenge_agrees,Lane.ord,Bool.toNat,endEq,beginEq]
  change _ ≤ gap e (H 0) (H 1) o + gap e (H 1) (H 2) o + gap e (H 2) (H 3) o + gap e (H 3) (H 4) o
  change gap e (H 0) (H 4) o ≤ _
  simp only [gap]
  omega


def flags (a : Answer p w) := (a.flagTag, a.flagWord)

private theorem scan_flags (ft : Tag p → Tag p) (fw : Tag p → Word w)
    (xs : List X) (l : X → Tag p) (a b : X → Word w) :
    flags (scan ft fw (xs.map fun x => (l x,a x))) =
    flags (scan ft fw (xs.map fun x => (l x,b x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := congrArg Prod.fst ih
    have hw := congrArg Prod.snd ih
    simp only [flags] at ht hw
    simp only [List.map_cons,scan,plus,flags,ht,hw]

private theorem rotation_flags (side : StashDPF.Side) (q : RSS (Tag p))
    (rows : Rows d p w) (c : GetCorrect.RotationTape T W) (j k : Fin d) :
    flags (selectKey side (GetCorrect.rotation T W q (laneRows rows j) c .dealer)) =
    flags (selectKey side (GetCorrect.rotation T W q (laneRows rows k) c .dealer)) := by
  cases side <;>
    simp only [selectKey, GetCorrect.rotation, evaluate, laneRows, rowSlice, List.map_map, Function.comp_def] <;>
    apply scan_flags

/-- Both flag shares in both rings are literally identical across words. -/
theorem common_flags (q : RSS (Tag p)) (rows : Rows d p w) (c : GetCorrect.RotationTape T W)
    (helper : Block d w) (j k : Fin d) :
    let a := GetCorrect.lookup T W q (laneRows rows j) c (helper j)
    let b := GetCorrect.lookup T W q (laneRows rows k) c (helper k)
    (flags a.1, flags a.2) = (flags b.1, flags b.2) := by
  apply Prod.ext
  · exact rotation_flags T W .left q rows c j k
  · exact rotation_flags T W .right q rows c j k

/-- Run the actual shared-key scans, then use one retained flag to select
all response words. The tag and word flag are common by `common_flags`. -/
theorem block_lookup_correct (q : RSS (Tag p)) (rows : Rows d p w) (c : GetCorrect.RotationTape T W)
    (h : Block d w) :
    (fun j => let a := GetCorrect.lookup T W q (laneRows rows j) c (h j); plus a.1 a.2) =
    (fun j => expected (total q) (clearRows (laneRows rows j))) :=
  funext fun j => GetCorrect.lookup_correct T W q (laneRows rows j) c (h j)

/-- Fix the shared flag once. Conditional on all input shares, the data
server sees a vector of honest arithmetic transcripts and (if corrupt) the
client sees its entire vector of response shares. Only the triples and
response masks are independent across words. -/
theorem data_reply_vector (s : Beaver.Side) (corrupt : Bool) (idx query : BitVec k)
    (flag : Word w × Word w) (stash db : Fin d → Word w × Word w) :
    UniformEquivalent
      (fun t : Fin d → ArithmeticWire.Triple (Word w) × Word w => fun j =>
        ArithmeticWire.wordReal s corrupt idx query flag (stash j) (db j) (t j).2 (t j).1)
      (fun t : Fin d → (Word w × ArithmeticWire.Noise (Word w)) × Word w => fun j =>
        ArithmeticWire.wordSim s (ArithmeticWire.own s (query,idx-query))
          (ArithmeticWire.own s flag) (ArithmeticWire.own s (stash j)) (ArithmeticWire.own s (db j))
          (t j).2 (if corrupt then some (idx,query,ArithmeticWire.wordValue flag (stash j) (db j)) else none)
          (t j).1) := by
  exact ⟨Iso.pi (fun j => (ArithmeticWire.wordIso s flag (stash j) (db j)).prod (Iso.refl _)),
    fun t => funext fun j => ArithmeticWire.word_data_sim s corrupt idx query flag (stash j) (db j) _ _⟩

/-- A colluding dealer and client receive a single fresh additive sharing
of the full selected block even conditional on all the actual triples and
all provisional shares. The word selector uses the same flag everywhere. -/
theorem dealer_reply_vector (t : Fin d → ArithmeticWire.Triple (Word w))
    (hit : Bool) (flag : Word w × Word w) (hf : ArithmeticWire.total flag = if hit then 1 else 0)
    (stash db : Fin d → Word w × Word w) :
    UniformEquivalent
      (fun r : Block d w => (t,fun j => Beaver.masked (ArithmeticWire.rawWord flag (stash j) (db j) (t j)) (r j)))
      (fun u : Block d w => (t,fun j =>
        (u j,(if hit then ArithmeticWire.total (stash j) else ArithmeticWire.total (db j)) - u j))) := by
  let raw j := ArithmeticWire.rawWord flag (stash j) (db j) (t j)
  refine ⟨Iso.pi (fun j => Beaver.maskIso (raw j).1), ?_⟩
  intro r
  apply Prod.ext
  · rfl
  funext j
  change ((raw j).1+r j,(if hit then ArithmeticWire.total (stash j) else ArithmeticWire.total (db j)) - ((raw j).1+r j)) = _
  rw [← ArithmeticWire.word_selected hit flag (stash j) (db j) hf, ← ArithmeticWire.word_correct _ _ _ (t j)]
  change ((raw j).1+r j,ArithmeticWire.total (raw j) - ((raw j).1+r j)) =
    ((raw j).1+r j,(raw j).2-r j)
  simp only [ArithmeticWire.total, Prod.mk.injEq,true_and]
  grind only


/-- Every word of the reply to every slot reconstructs under the same
rotation seeds, tag selectors and physical read. The payload mask and
triple arguments may be arbitrary functions of the word and slot. -/
theorem epoch_correct (dbLabels stashLabels : Addr n m → Tag p)
    (dinj : Function.Injective dbLabels) (sinj : Function.Injective stashLabels)
    (perm : Layout n m) (db : Fin d → Fin n → Word w) (q : Trace n m)
    (rowPads : Fin d → Fin m → Word w × Word w) (queryPads : Fin m → Tag p × Tag p)
    (rot : Fin m → GetCorrect.RotationTape T W) (helper : Fin d → Fin m → Word w)
    (pads : Fin m → (Tag p × Tag p) × (Tag p × Tag p))
    (tags : Fin m → ArithmeticWire.TagTriples (Tag p))
    (tablePads : Fin d → Addr n m → Word w) (word : Fin d → Fin m → ArithmeticWire.Triple (Word w))
    (mask : Fin d → Fin m → Word w) :
    ∀ (i : Fin m) (j : Fin d),
      let a := GetCorrect.lookup T W (GetCorrect.split3 (stashLabels (.inl (q i))) (queryPads i))
        ((GetCorrect.prior i).map (GetCorrect.row stashLabels perm (db j) q (rowPads j))) (rot i) (helper j i)
      let out := GetCorrect.finish a dbLabels stashLabels perm (db j) q i (pads i) (tags i)
        (tablePads j) (word j i) (mask j i)
      out.openedRead = dbLabels (accessed q i) ∧ out.appendedLabel = stashLabels (accessed q i) ∧
      out.position = some (perm.toFun (accessed q i)) ∧ out.replies.map Beaver.reconstruct = some (db j (q i)) :=
  fun i j => GetCorrect.get_correct T W dbLabels stashLabels dinj sinj perm (db j) q i
    (rowPads j) (queryPads i) (rot i) (helper j i) (pads i) (tags i) (tablePads j) (word j i) (mask j i)

end Shark.BlockWords
