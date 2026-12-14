import Shark.StashDPF
import Shark.ArithmeticWire

namespace Shark.RawSlot

open StashDPF (Scheme Tag Word Party Lane Front LookupTape WireView Row)
open ArithmeticWire (Triple Pair TagInputs TagTriples SelectorTape Noise)

/-- Count accepting pairs of independent, equiprobable tapes. -/
def count (xs : List X) (ys : List Y) (test : X → Y → Bool) : Nat :=
  (xs.map fun x => ys.countP (test x)).sum

def dist (a b : Nat) := (a-b)+(b-a)

private theorem sum_add (xs : List X) (a b : X → Nat) :
    (xs.map fun x => a x + b x).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem count_swap (xs : List X) (ys : List Y) (o : X → Y → Bool) :
    count xs ys o = count ys xs (fun y x => o x y) := by
  have indicators (p : Y → Bool) :
      (ys.map fun y => if p y then 1 else 0).sum = ys.countP p := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]; omega
  induction xs with
  | nil =>
    have zero := indicators (fun _ => false)
    simpa [count] using zero.symm
  | cons x xs ih =>
    simp only [count, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [sum_add, indicators, ih]
    omega

private theorem sum_dist (ys : List Y) (a b : Y → Nat) :
    dist (ys.map a).sum (ys.map b).sum ≤ (ys.map fun y => dist (a y) (b y)).sum := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih => simp only [dist, List.map_cons, List.sum_cons] at *; omega

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
abbrev DealerWords := Front T W × ((j : Lane) → j.Coin T W) → Word w × Word w

/-- The four single-key losses, counted over the independent coins used by
the arithmetic simulator. Each reduction gets just its challenge key, applies
the genuine continuation and tests the complete pair of views. -/
def conditionalFourLosses (e : NonemptyEnumeration (LookupTape T W)) (a : NonemptyEnumeration Z)
    (party : Party) (q : StashDPF.RSS (Tag p)) (rows : List (Row p w))
    (next : WireView T W → Z → V) (event : WireView T W × V → Bool) :=
  let loss (u : Z) (j : Lane) := StashDPF.gap e
    (StashDPF.challenge T W j false party (StashDPF.components party q)
      (StashDPF.localRows party rows) (StashDPF.total q))
    (StashDPF.challenge T W j true party (StashDPF.components party q)
      (StashDPF.localRows party rows) (StashDPF.total q))
    (fun view => event (view,next view u))
  (a.tapes.map fun u => loss u .leftTag + loss u .leftWord +
    loss u .rightTag + loss u .rightWord).sum

def rawCount (e : NonemptyEnumeration (LookupTape T W)) (a : NonemptyEnumeration A)
    (party : Party) (q : StashDPF.RSS (Tag p)) (rows : List (Row p w))
    (dealerWords : DealerWords T W) (raw : LookupTape T W → A → V)
    (event : WireView T W × V → Bool) :=
  count e.tapes a.tapes fun t u => event (StashDPF.real T W party q rows dealerWords t,raw t u)

def simCount (e : NonemptyEnumeration (LookupTape T W)) (a : NonemptyEnumeration Z)
    (party : Party) (q : StashDPF.RSS (Tag p)) (rows : List (Row p w))
    (next : WireView T W → Z → V) (event : WireView T W × V → Bool) :=
  count e.tapes a.tapes fun t u =>
    let v := StashDPF.simulate T W party (StashDPF.components party q) (StashDPF.localRows party rows) t
    event (v,next v u)

/-- First change arithmetic coordinates for each fixed lookup tape, including
its hidden key-generation seeds. Only after doing so are the four keys
changed. The continuation for those hybrids has access only to the role's
lookup view and its own fresh arithmetic coins. -/
theorem continuation_bound_per_coin (e : NonemptyEnumeration (LookupTape T W))
    (a : NonemptyEnumeration A) (z : NonemptyEnumeration Z) (party : Party)
    (q : StashDPF.RSS (Tag p)) (rows : List (Row p w)) (dealerWords : DealerWords T W)
    (raw : LookupTape T W → A → V) (next : WireView T W → Z → V)
    (h : ∀ t, UniformEquivalent (raw t) (next (StashDPF.real T W party q rows dealerWords t)))
    (event : WireView T W × V → Bool) :
    dist (rawCount T W e a party q rows dealerWords raw event)
      (simCount T W e z party q rows next event) ≤ conditionalFourLosses T W e z party q rows next event := by
  let real := StashDPF.real T W party q rows dealerWords
  let sim := StashDPF.simulate T W party (StashDPF.components party q) (StashDPF.localRows party rows)
  let obs u v := event (v,next v u)
  have fixed (t : LookupTape T W) := (h t).eventCount_eq a.tapes z.tapes a.nodup z.nodup
    a.complete z.complete (fun v => event (real t,v))
  change dist (count e.tapes a.tapes fun t u => event (real t,raw t u))
    (count e.tapes z.tapes fun t u => obs u (sim t)) ≤ _
  have normalized : count e.tapes a.tapes (fun t u => event (real t,raw t u)) =
      count e.tapes z.tapes (fun t u => obs u (real t)) := by
    unfold count; simp only [fixed, real, obs]
  rw [normalized, count_swap e.tapes z.tapes, count_swap e.tapes z.tapes]
  apply Nat.le_trans (sum_dist _ _ _)
  unfold conditionalFourLosses
  induction z.tapes with
  | nil => exact Nat.le_refl 0
  | cons u us ih =>
    exact Nat.add_le_add (StashDPF.wire_privacy T W e party q rows dealerWords (obs u)) ih

/-- Count for a randomized single-key challenge, including fresh arithmetic
coins in the distinguisher itself. -/
def continued (e : NonemptyEnumeration X) (z : NonemptyEnumeration Z)
    (lookup : X → L) (next : L → Z → V) (event : L × V → Bool) :=
  count e.tapes z.tapes fun t u => event (lookup t,next (lookup t) u)

/-- Four ordinary randomized single-key advantages. Here the difference of
counts is taken *after* summing over the independent arithmetic coins. -/
def fourLosses (e : NonemptyEnumeration (LookupTape T W)) (z : NonemptyEnumeration Z)
    (party : Party) (q : StashDPF.RSS (Tag p)) (rows : List (Row p w))
    (next : WireView T W → Z → V) (event : WireView T W × V → Bool) :=
  let score j b := continued e z
    (StashDPF.challenge T W j b party (StashDPF.components party q)
      (StashDPF.localRows party rows) (StashDPF.total q)) next event
  let loss j := dist (score j false) (score j true)
  loss .leftTag + loss .leftWord + loss .rightTag + loss .rightWord

private theorem continued_eq (e : NonemptyEnumeration X) (z : NonemptyEnumeration Z)
    (f g : X → L) (h : UniformEquivalent f g) (next : L → Z → V) (event : L × V → Bool) :
    continued e z f next event = continued e z g next event := by
  unfold continued
  rw [count_swap e.tapes z.tapes, count_swap e.tapes z.tapes]
  have eq (u : Z) := h.eventCount_eq e.tapes e.tapes e.nodup e.nodup e.complete e.complete
    (fun v => event (v,next v u))
  simp only [count,eq]

/-- Sharper randomized-observer form of the continuation bound. Each of the
four losses has the same denominator as the joint experiment. -/
theorem continuation_bound (e : NonemptyEnumeration (LookupTape T W))
    (a : NonemptyEnumeration A) (z : NonemptyEnumeration Z) (party : Party)
    (q : StashDPF.RSS (Tag p)) (rows : List (Row p w)) (dealerWords : DealerWords T W)
    (raw : LookupTape T W → A → V) (next : WireView T W → Z → V)
    (h : ∀ t, UniformEquivalent (raw t) (next (StashDPF.real T W party q rows dealerWords t)))
    (event : WireView T W × V → Bool) :
    dist (rawCount T W e a party q rows dealerWords raw event)
      (simCount T W e z party q rows next event) ≤ fourLosses T W e z party q rows next event := by
  let real := StashDPF.real T W party q rows dealerWords
  let H i := StashDPF.hybrid T W i party (StashDPF.components party q) (StashDPF.localRows party rows)
    (StashDPF.total q)
  let score i := continued e z (H i) next event
  have fixed (t : LookupTape T W) := (h t).eventCount_eq a.tapes z.tapes a.nodup z.nodup
    a.complete z.complete (fun v => event (real t,v))
  have normalized : rawCount T W e a party q rows dealerWords raw event =
      continued e z real next event := by
    simp only [rawCount,continued,count,real] at fixed ⊢
    simp only [fixed]
  have start := continued_eq e z real (H 0)
    (StashDPF.real_eq_hybrid_zero T W party q rows dealerWords) next event
  have endEq : H 4 = StashDPF.simulate T W party (StashDPF.components party q)
      (StashDPF.localRows party rows) :=
    funext fun t => StashDPF.hybrid_four T W party _ _ _ t
  have stop : simCount T W e z party q rows next event = score 4 :=
    congrArg (fun f => continued e z f next event) endEq.symm
  rw [normalized,start,stop]
  simp only [fourLosses, StashDPF.challenge_old, StashDPF.challenge_new, StashDPF.Lane.ord]
  change dist (score 0) (score 4) ≤ dist (score 0) (score 1) + dist (score 1) (score 2) +
    dist (score 2) (score 3) + dist (score 3) (score 4)
  unfold dist; omega

structure Inputs (p k w : Nat) where
  tags : TagInputs (Tag p)
  flagWord : Pair (Word w)
  stashBlock : Pair (Word w)
  dbBlock : Pair (Word w)
  corrupt : Bool
  index : Word k
  query : Word k
  mask : Word w

structure DataLocal (p k w : Nat) where
  dbTag : Tag p
  dbDummy : Tag p
  stashTag : Tag p
  stashDummy : Tag p
  openedDB : Tag p
  openedAppend : Tag p
  ownQuery : Word k
  ownDB : Word w
  mask : Word w
  client : Option (Word k × Word k × Word w)

def client (x : Inputs p k w) :=
  if x.corrupt then some (x.index,x.query,ArithmeticWire.wordValue x.flagWord x.stashBlock x.dbBlock)
  else none

def sideInputs (s : Beaver.Side) (x : Inputs p k w) : DataLocal p k w :=
  let t := x.tags
  ⟨ArithmeticWire.own s t.dbTag, ArithmeticWire.own s t.dbDummy,
   ArithmeticWire.own s t.stashTag, ArithmeticWire.own s t.stashDummy,
   ArithmeticWire.selected t.flag t.dbTag t.dbDummy, ArithmeticWire.selected t.flag t.stashTag t.stashDummy,
   ArithmeticWire.own s (x.query,x.index-x.query),ArithmeticWire.own s x.dbBlock,x.mask,client x⟩

def retained (s : Beaver.Side) (x : Inputs p k w) : StashDPF.Answer p w :=
  ⟨ArithmeticWire.own s x.tags.flag,ArithmeticWire.own s x.flagWord,ArithmeticWire.own s x.stashBlock⟩

def asParty : Beaver.Side → Party | .first => .one | .second => .two

abbrev DataRaw (p w : Nat) := TagTriples (Tag p) × Triple (Word w)
abbrev DataCoins (p w : Nat) := (SelectorTape (Tag p) × SelectorTape (Tag p)) × (Word w × Noise (Word w))

def dataReal (s : Beaver.Side) (x : Inputs p k w) (u : DataRaw p w) :=
  ((ArithmeticWire.selectorReal s x.tags.flag x.tags.dbTag x.tags.dbDummy u.1.1,
    ArithmeticWire.selectorReal s x.tags.flag x.tags.stashTag x.tags.stashDummy u.1.2),
    ArithmeticWire.wordReal s x.corrupt x.index x.query x.flagWord x.stashBlock x.dbBlock x.mask u.2)

def dataNext (s : Beaver.Side) (aux : WireView T W → DataLocal p k w)
    (v : WireView T W) (u : DataCoins p w) :=
  let a := aux v
  let out := v.output.getD ⟨0,0,0⟩
  ((ArithmeticWire.selectorSim s out.flagTag a.dbTag a.dbDummy a.openedDB u.1.1,
    ArithmeticWire.selectorSim s out.flagTag a.stashTag a.stashDummy a.openedAppend u.1.2),
    ArithmeticWire.wordSim s a.ownQuery out.flagWord out.block a.ownDB a.mask a.client u.2)

theorem data_normalizes (s : Beaver.Side) (x : Inputs p k w)
    (aux : WireView T W → DataLocal p k w) (v : WireView T W)
    (output : v.output = some (retained s x)) (inputsEq : aux v = sideInputs s x) :
    UniformEquivalent (dataReal s x) (dataNext T W s aux v) := by
  unfold dataReal dataNext
  rw [output,inputsEq]
  exact ArithmeticWire.data_step_sim (p+1) s x.tags x.corrupt x.index x.query x.flagWord
    x.stashBlock x.dbBlock x.mask

/-- The only stitching hypotheses are equalities of values at protocol wire
boundaries. The flag shares in the two rings and the retained block all come
from this exact DPF evaluation, including empty scans. -/
theorem data_slot_bound (e : NonemptyEnumeration (LookupTape T W))
    (a : NonemptyEnumeration (DataRaw p w)) (z : NonemptyEnumeration (DataCoins p w))
    (s : Beaver.Side) (q : StashDPF.RSS (Tag p)) (rows : List (Row p w))
    (ds : DealerWords T W) (inputs : LookupTape T W → Inputs p k w)
    (aux : WireView T W → DataLocal p k w)
    (consistent : ∀ t, let v := StashDPF.real T W (asParty s) q rows ds t
      v.output = some (retained s (inputs t)) ∧ aux v = sideInputs s (inputs t))
    (event : _ → Bool) :
    dist (rawCount T W e a (asParty s) q rows ds (fun t => dataReal s (inputs t)) event)
      (simCount T W e z (asParty s) q rows (dataNext T W s aux) event) ≤
      fourLosses T W e z (asParty s) q rows (dataNext T W s aux) event := by
  apply continuation_bound
  intro t
  obtain ⟨output, inputsEq⟩ := consistent t
  exact data_normalizes T W s (inputs t) aux _ output inputsEq

abbrev DealerCoins (p w : Nat) := (TagTriples (Tag p) × Triple (Word w)) × Word w
structure DealerLocal (p k w : Nat) where
  append : Tag p
  client : Option (Word k × Word k × Word w)

def dealerReal (x : Inputs p k w) (u : DealerCoins p w) :=
  ArithmeticWire.dealerReal x.tags u.1.1 x.corrupt x.index x.query x.flagWord
    x.stashBlock x.dbBlock u.1.2 u.2

def dealerNext (aux : WireView T W → DealerLocal p k w) (v : WireView T W) (u : DealerCoins p w) :=
  ArithmeticWire.dealerSim u.1.1 (aux v).append u.1.2 (aux v).client u.2

private theorem keepPrefix (a : X → Y → V) (b : X → Z → V)
    (eq : ∀ x, UniformEquivalent (a x) (b x)) :
    UniformEquivalent (fun u : X × Y => a u.1 u.2) (fun u : X × Z => b u.1 u.2) := by
  let e (x : X) := Classical.choose (eq x)
  refine ⟨⟨fun t => (t.1,(e t.1).toFun t.2), fun t => (t.1,(e t.1).invFun t.2),
    fun t => Prod.ext rfl ((e t.1).left_inv t.2), fun t => Prod.ext rfl ((e t.1).right_inv t.2)⟩,
    fun t => Classical.choose_spec (eq t.1) t.2⟩

def dealerLocal (x : Inputs p k w) : DealerLocal p k w :=
  ⟨ArithmeticWire.selected x.tags.flag x.tags.stashTag x.tags.stashDummy,client x⟩

theorem dealer_normalizes (x : Inputs p k w) (aux : WireView T W → DealerLocal p k w)
    (v : WireView T W) (inputsEq : aux v = dealerLocal x) :
    UniformEquivalent (dealerReal x) (dealerNext T W aux v) := by
  unfold dealerReal dealerNext
  rw [inputsEq]
  apply keepPrefix
    (fun ab : TagTriples (Tag p) × Triple (Word w) =>
      ArithmeticWire.dealerReal x.tags ab.1 x.corrupt x.index x.query x.flagWord x.stashBlock x.dbBlock ab.2)
    (fun ab : TagTriples (Tag p) × Triple (Word w) =>
      ArithmeticWire.dealerSim ab.1 (ArithmeticWire.selected x.tags.flag x.tags.stashTag x.tags.stashDummy)
        ab.2 (client x))
  intro ab
  apply ArithmeticWire.dealer_sim

/-- The dealer retains the five sampled triples and both client reply shares
when the client colludes. The only arithmetic tag exposed to it is append. -/
theorem dealer_slot_bound (e : NonemptyEnumeration (LookupTape T W))
    (a : NonemptyEnumeration (DealerCoins p w)) (q : StashDPF.RSS (Tag p))
    (rows : List (Row p w)) (ds : DealerWords T W) (inputs : LookupTape T W → Inputs p k w)
    (aux : WireView T W → DealerLocal p k w)
    (consistent : ∀ t, let x := inputs t
      aux (StashDPF.real T W .dealer q rows ds t) =
        ⟨ArithmeticWire.selected x.tags.flag x.tags.stashTag x.tags.stashDummy,client x⟩)
    (event : _ → Bool) :
    dist (rawCount T W e a .dealer q rows ds (fun t => dealerReal (inputs t)) event)
      (simCount T W e a .dealer q rows (dealerNext T W aux) event) ≤
      fourLosses T W e a .dealer q rows (dealerNext T W aux) event := by
  apply continuation_bound
  intro t
  exact dealer_normalizes T W (inputs t) aux _ (consistent t)

end Shark.RawSlot
