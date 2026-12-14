import Shark.Finite
import Shark.Tags
import Shark.Shape

namespace Shark.StashDPF

abbrev Tag (p : Nat) := Fin (p + 1)
abbrev Word (w : Nat) := BitVec w

inductive Party | dealer | one | two deriving DecidableEq, Repr
def Party.next : Party → Party | .dealer => .one | .one => .two | .two => .dealer
def Party.prev : Party → Party | .dealer => .two | .one => .dealer | .two => .one

/-- The missing party names the component: the other two hold identical copies. -/
abbrev RSS (X : Type) := Party → X
def components (s : Party) (x : RSS X) := (x s.prev, x s.next)
def total [Add X] (x : RSS X) := x .dealer + x .one + x .two

structure Scheme (X Y : Type) [DecidableEq X] [Add Y] [OfNat Y 0] [OfNat Y 1] where
  Key : Type
  Coins : Type
  gen : X → Coins → Key × Key
  left : Key → X → Y
  right : Key → X → Y
  correct : ∀ target coins x, left (gen target coins).1 x + right (gen target coins).2 x =
    if x = target then 1 else 0
  keyShape : Circuits.Shape Key
  coinsShape : Circuits.Shape Coins

section
variable {X Y : Type} [DecidableEq X] [Add Y] [OfNat Y 0] [OfNat Y 1] (s : Scheme X Y)

instance : Circuits.Shape s.Key := s.keyShape
instance : Circuits.Shape s.Coins := s.coinsShape
end

abbrev Row (p w : Nat) := Tag p × RSS (Word w)
abbrev LocalRow (p w : Nat) := Tag p × (Word w × Word w)
def localRows (s : Party) (rows : List (Row p w)) : List (LocalRow p w) :=
  rows.map fun (l, b) => (l, components s b)

structure Answer (p w : Nat) where
  flagTag : Tag p
  flagWord : Word w
  block : Word w

def plus (a b : Answer p w) : Answer p w :=
  ⟨a.flagTag+b.flagTag, a.flagWord+b.flagWord, a.block+b.block⟩

def scan (ft : Tag p → Tag p) (fw : Tag p → Word w) : List (Tag p × Word w) → Answer p w
  | [] => ⟨0,0,0⟩
  | (label, word) :: tail => plus ⟨ft label, fw label, fw label * word⟩ (scan ft fw tail)

def expected (target : Tag p) (rows : List (Tag p × Word w)) : Answer p w :=
  scan (fun l => if l = target then 1 else 0) (fun l => if l = target then 1 else 0) rows

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
abbrev Keys := T.Key × W.Key
abbrev Seeds := T.Coins × W.Coins
def keys (alpha : Tag p) (s : Seeds T W) : Keys T W × Keys T W :=
  let kt := T.gen alpha s.1
  let kw := W.gen alpha s.2
  ((kt.1,kw.1),(kt.2,kw.2))

inductive Side | left | right
def selectKey (s : Side) (ks : X × X) := match s with | .left => ks.1 | .right => ks.2
def evaluate (side : Side) (key : Keys T W) (r : Tag p) (rows : List (Tag p × Word w)) :
    Answer p w :=
  match side with
  | .left => scan (fun l => T.left key.1 (l+r)) (fun l => W.left key.2 (l+r)) rows
  | .right => scan (fun l => T.right key.1 (l+r)) (fun l => W.right key.2 (l+r)) rows

theorem rotation_correct (target r : Tag p) (seed : Seeds T W) (rows : List (Tag p × Word w)) :
    let k := keys T W (target+r) seed
    plus (evaluate T W .left k.1 r rows) (evaluate T W .right k.2 r rows) =
      expected target rows := by
  induction rows with
  | nil => simp [evaluate, expected, scan, plus]
  | cons head tail ih =>
    rcases head with ⟨l,x⟩
    have ht := T.correct (target+r) seed.1 (l+r)
    have hw := W.correct (target+r) seed.2 (l+r)
    have eq : (l+r = target+r) ↔ l=target := by constructor <;> intro h <;> grind only
    simp only [eq] at ht hw
    have h₁ := congrArg Answer.flagTag ih
    have h₂ := congrArg Answer.flagWord ih
    have h₃ := congrArg Answer.block ih
    simp only [keys, evaluate, expected, scan, plus, Answer.mk.injEq] at h₁ h₂ h₃ ⊢
    exact ⟨by grind only, by grind only, by grind only⟩

def rowSlice (g : Party) (rows : List (Row p w)) : List (Tag p × Word w) :=
  rows.map fun (l,x) => (l,x g)
def clearRows (rows : List (Row p w)) : List (Tag p × Word w) :=
  rows.map fun (l,x) => (l,total x)

/-- One rotation's flag is already the whole count. The three word outputs
correspond to three *different* replicated components. -/
theorem slices_correct (target : Tag p) (rows : List (Row p w)) :
    (expected target (rowSlice .dealer rows)).flagTag = (expected target (clearRows rows)).flagTag ∧
    (expected target (rowSlice .dealer rows)).flagWord = (expected target (clearRows rows)).flagWord ∧
    (expected target (rowSlice .dealer rows)).block + (expected target (rowSlice .one rows)).block +
      (expected target (rowSlice .two rows)).block = (expected target (clearRows rows)).block := by
  induction rows with
  | nil => simp [rowSlice, clearRows, expected, scan]
  | cons hd tl ih =>
    rcases hd with ⟨l,x⟩
    simp only [rowSlice, clearRows, total, List.map_cons, expected, scan, plus] at ih ⊢
    obtain ⟨h₁,h₂,h₃⟩ := ih
    exact ⟨by rw [h₁], by rw [h₂], by grind only⟩

structure Generator (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) where
  incoming : Tag p × Tag p
  seeds : Seeds T W
  sent : Keys T W × Keys T W

structure Evaluator (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) where
  masks : Tag p × Tag p  -- Own and peer coins, in that order.
  sent : Tag p
  received : Keys T W
  result : Answer p w

def genView (incoming : Tag p × Tag p) (seeds : Seeds T W) : Generator T W :=
  ⟨incoming, seeds, keys T W (incoming.1+incoming.2) seeds⟩

def evalView (side : Side) (piece : Tag p) (masks : Tag p × Tag p) (recv : Keys T W)
    (rows : List (Tag p × Word w)) : Evaluator T W :=
  ⟨masks, piece + masks.1, recv, evaluate T W side recv (masks.1+masks.2) rows⟩

/-- In the generator rotation, the two evaluator query messages partition all
three query shares. Translating the independent private masks makes these two
incoming messages independently uniform even conditional on all query shares. -/
def incoming (g : Party) (x : RSS (Tag p)) (masks : Tag p × Tag p) :=
  (x g + x g.prev + masks.1, x g.next + masks.2)

theorem incoming_target (g : Party) (x : RSS (Tag p)) (masks : Tag p × Tag p) :
    (incoming g x masks).1 + (incoming g x masks).2 = total x + (masks.1 + masks.2) := by
  cases g <;> simp only [incoming, total, Party.prev, Party.next] <;> grind only

def generatorIso (g : Party) (x : RSS (Tag p)) : Iso (Tag p × Tag p) (Tag p × Tag p) where
  toFun := incoming g x
  invFun v := (v.1 - (x g + x g.prev), v.2 - x g.next)
  left_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> simp only [incoming] <;> grind only
  right_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> simp only [incoming] <;> grind only

/-- The dealer splits its two contributions to a word into two transfers. -/
def transfers (a b r : Word w) := (a+r, b-r)
theorem transfers_correct (a b r : Word w) : (transfers a b r).1 + (transfers a b r).2 = a+b := by
  simp only [transfers]; grind only

/-- A single data server receives a uniformly masked word, even conditional
on all six DPF keys and both other parties' subprotocol coins before this split. -/
def transferIso (side : Side) (a b : Word w) : Iso (Word w) (Word w) :=
  match side with
  | .left => ⟨fun r => a+r, fun v => v-a, by intro; grind only, by intro; grind only⟩
  | .right => ⟨fun r => b-r, fun v => b-v, by intro; grind only, by intro; grind only⟩

inductive Handoff (w : Nat)
  | dealer (coin toOne toTwo : Word w)
  | data (received : Word w)

structure WireView (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) where
  role : Party
  localQuery : Tag p × Tag p
  rows : List (LocalRow p w)
  generator : Generator T W
  left : Evaluator T W
  right : Evaluator T W
  handoff : Handoff w
  /-- Includes both retained flag shares and the reshared word, on data servers only. -/
  output : Option (Answer p w)

/-- These coins are independent of the two DPF seeds for *each* rotation
in which the corrupt party is an evaluator. The generator's coins are visible. -/
structure Front (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) where
  genPair : Tag p × Tag p
  genSeed : Seeds T W
  leftMasks : Tag p × Tag p
  rightMasks : Tag p × Tag p

inductive Lane | leftTag | leftWord | rightTag | rightWord deriving DecidableEq, Repr

def Lane.ord : Lane → Nat | .leftTag => 0 | .leftWord => 1 | .rightTag => 2 | .rightWord => 3
def Lane.Key : Lane → Type | .leftTag | .rightTag => T.Key | _ => W.Key
def Lane.Coin : Lane → Type | .leftTag | .rightTag => T.Coins | _ => W.Coins

instance (l : Lane) : Circuits.Shape (l.Key T W) := by
  cases l <;> simp only [Lane.Key] <;> infer_instance

instance (l : Lane) : Circuits.Shape (l.Coin T W) := by
  cases l <;> simp only [Lane.Coin] <;> infer_instance

def receiveKey : (j : Lane) → Tag p → j.Coin T W → j.Key T W
  | .leftTag, x, c => (T.gen x c).1
  | .rightTag, x, c => (T.gen x c).2
  | .leftWord, x, c => (W.gen x c).1
  | .rightWord, x, c => (W.gen x c).2

abbrev LookupTape := (Front T W × ((j : Lane) → j.Coin T W)) × Word w

def maskedPoint (target : Tag p) (v : Front T W) (j : Lane) : Tag p :=
  let rs := match j with
    | .leftTag | .leftWord => v.leftMasks
    | _ => v.rightMasks
  target + (rs.1+rs.2)

def project (party : Party) (localQuery : Tag p × Tag p) (rows : List (LocalRow p w))
    (v : Front T W) (k : (j : Lane) → j.Key T W) (helper : Word w) : WireView T W :=
  let l := evalView T W .left (localQuery.1+localQuery.2) v.leftMasks
    (k .leftTag,k .leftWord) (rows.map fun (label, a, _) => (label, a))
  let r := evalView T W .right localQuery.1 v.rightMasks
    (k .rightTag,k .rightWord) (rows.map fun (label, _, b) => (label, b))
  let word := l.result.block+r.result.block+helper
  let (out, h) := match party with
    | .dealer => (none, Handoff.dealer helper (l.result.block+helper) (r.result.block-helper))
    | .one => (some { l.result with block := word }, Handoff.data helper)
    | .two => (some { r.result with block := word }, Handoff.data helper)
  ⟨party,localQuery,rows,genView T W v.genPair v.genSeed,l,r,h,out⟩

/-- Reconstruction from the three rotations. Each pair is ordered by the
left then right evaluator. The dealer is generator zero. Only the zero
rotation supplies the flag. The helper word may be arbitrary. -/
def combine (r : Party → Answer p w × Answer p w) (h : Word w) : Answer p w × Answer p w :=
  let tx := transfers (r .two).1.block (r .one).2.block h
  let one := (r .dealer).1
  let two := (r .dealer).2
  ({one with block := one.block + (r .two).2.block + tx.1},
   {two with block := (r .one).1.block + two.block + tx.2})

theorem combine_correct (target : Tag p) (rows : List (Row p w))
    (r : Party → Answer p w × Answer p w) (h : Word w)
    (ok : ∀ g, plus (r g).1 (r g).2 = expected target (rowSlice g rows)) :
    plus (combine r h).1 (combine r h).2 = expected target (clearRows rows) := by
  have h0 := ok .dealer
  have h1 := congrArg Answer.block (ok .one)
  have h2 := congrArg Answer.block (ok .two)
  have ht := congrArg Answer.flagTag h0
  have hw := congrArg Answer.flagWord h0
  have hb := congrArg Answer.block h0
  obtain ⟨st,sw,sb⟩ := slices_correct target rows
  cases he : expected target (clearRows rows) with
  | mk f g b =>
    rw [he] at st sw sb
    simp only [combine, plus, transfers, Answer.mk.injEq] at ht hw hb h1 h2 st sw sb ⊢
    exact ⟨ht.trans st, hw.trans sw, by grind only⟩

/-- Actual party-local wire projection. `dealerWords` may compute the two
dealer partial sums from *all* pre-resharing coins and the other parties'
private inputs. No independence of those partial sums from key generation
is required. `LookupTape` supplies an independent final helper coin. -/
def real (party : Party) (q : RSS (Tag p)) (rows : List (Row p w))
    (dealerWords : Front T W × ((j : Lane) → j.Coin T W) → Word w × Word w)
    (t : LookupTape T W) : WireView T W :=
  let f := t.1.1
  let ds := dealerWords t.1
  let helper := match party with | .dealer => t.2 | .one => ds.1+t.2 | .two => ds.2-t.2
  project T W party (components party q) (localRows party rows)
    { f with genPair := incoming party q f.genPair }
    (fun j => receiveKey T W j (maskedPoint T W (total q) f j) (t.1.2 j)) helper

def hybridKeys (i : Nat) (target : Tag p) (f : Front T W)
    (seed : (j : Lane) → j.Coin T W) (j : Lane) : j.Key T W :=
  receiveKey T W j (if j.ord < i then 0 else maskedPoint T W target f j) (seed j)

def hybrid (i : Nat) (party : Party) (q : Tag p × Tag p) (rows : List (LocalRow p w))
    (target : Tag p) (t : LookupTape T W) : WireView T W :=
  project T W party q rows t.1.1 (hybridKeys T W i target t.1.1 t.1.2) t.2

/-- All seed generation, local row evaluations, and the outputs read by later
protocol steps are jointly sampled. There is no fresh independent flag share
at the output of a DPF scan, e.g. an empty scan has both flags zero. -/
def simulate (party : Party) (q : Tag p × Tag p) (rows : List (LocalRow p w))
    (t : LookupTape T W) : WireView T W :=
  project T W party q rows t.1.1 (fun j => receiveKey T W j 0 (t.1.2 j)) t.2

theorem hybrid_four (party : Party) (q : Tag p × Tag p) (rows : List (LocalRow p w))
    (target : Tag p) (t : LookupTape T W) :
    hybrid T W 4 party q rows target t = simulate T W party q rows t := by
  unfold hybrid simulate
  congr 1
  funext j
  cases j <;> rfl

private def frontIso (party : Party) (q : RSS (Tag p)) : Iso (Front T W) (Front T W) where
  toFun f := { f with genPair := (generatorIso party q).toFun f.genPair }
  invFun f := { f with genPair := (generatorIso party q).invFun f.genPair }
  left_inv f := by simp only [Iso.left_inv]
  right_inv f := by simp only [Iso.right_inv]

private def fiberIso (e : Iso A A) (f : A → Iso B B) : Iso (A × B) (A × B) where
  toFun t := (e.toFun t.1, (f t.1).toFun t.2)
  invFun t := (e.invFun t.1,(f (e.invFun t.1)).invFun t.2)
  left_inv t := by simp only [e.left_inv, Iso.left_inv]
  right_inv t := by simp only [e.right_inv, Iso.right_inv]

theorem real_eq_hybrid_zero (party : Party) (q : RSS (Tag p)) (rows : List (Row p w))
    (dealerWords : Front T W × ((j : Lane) → j.Coin T W) → Word w × Word w) :
    UniformEquivalent (real T W party q rows dealerWords)
      (hybrid T W 0 party (components party q) (localRows party rows) (total q)) := by
  let h := fun z => match party with
    | .dealer => Iso.refl (Word w)
    | .one => transferIso .left (dealerWords z).1 (dealerWords z).2
    | .two => transferIso .right (dealerWords z).1 (dealerWords z).2
  refine ⟨fiberIso ((frontIso T W party q).prod (Iso.refl _)) h, ?_⟩
  intro t
  cases party <;> unfold hybrid real <;> congr 1

private theorem ord_injective {j k : Lane} (h : j.ord = k.ord) : j=k := by
  cases j <;> cases k <;> simp_all [Lane.ord]

/-- An ordinary single-key distinguisher receives exactly the key on lane
`k`. It can generate every other key independently. Its type prevents
access to the challenged generator's seed or companion key. Its two challenge
points are the locally constructed masked target and zero. -/
def continueChallenge (k : Lane) (party : Party) (q : Tag p × Tag p) (rows : List (LocalRow p w))
    (target : Tag p) (f : Front T W) (helper : Word w)
    (others : (j : Lane) → j ≠ k → j.Coin T W) (supplied : k.Key T W) : WireView T W :=
  project T W party q rows f (fun j =>
    if h : j = k then h ▸ supplied
    else receiveKey T W j (if j.ord < k.ord then 0 else maskedPoint T W target f j) (others j h))
    helper

def challenge (k : Lane) (dummy : Bool) (party : Party) (q : Tag p × Tag p)
    (rows : List (LocalRow p w)) (target : Tag p) (t : LookupTape T W) : WireView T W :=
  let f := t.1.1
  let point := if dummy then 0 else maskedPoint T W target f k
  continueChallenge T W k party q rows target f t.2 (fun j _ => t.1.2 j)
    (receiveKey T W k point (t.1.2 k))

theorem challenge_old (k : Lane) (party : Party) (q : Tag p × Tag p)
    (rows : List (LocalRow p w)) (target : Tag p) :
    challenge T W k false party q rows target = hybrid T W k.ord party q rows target := by
  funext t
  simp only [challenge, continueChallenge, hybrid]
  apply congrArg (fun ks => project T W party q rows t.1.1 ks t.2)
  funext j
  by_cases hj : j=k
  · subst j; simp [hybridKeys]
  · simp [hybridKeys, hj]

theorem challenge_new (k : Lane) (party : Party) (q : Tag p × Tag p)
    (rows : List (LocalRow p w)) (target : Tag p) :
    challenge T W k true party q rows target = hybrid T W (k.ord+1) party q rows target := by
  funext t
  simp only [challenge, continueChallenge, hybrid]
  apply congrArg (fun ks => project T W party q rows t.1.1 ks t.2)
  funext j
  by_cases hj : j=k
  · subst j; simp [hybridKeys]
  · have ne : j.ord ≠ k.ord := fun h => hj (ord_injective h)
    have lt : (j.ord < k.ord+1) ↔ (j.ord < k.ord) := by omega
    simp [hybridKeys, hj, lt]

/-- Unnormalized distinguishing advantage on a common finite uniform tape;
division by `tapes.tapes.length` gives the probability advantage. -/
def gap (tapes : NonemptyEnumeration A) (a b : A → V) (event : V → Bool) : Nat :=
  let lhs := tapes.tapes.countP (fun t => event (a t))
  let rhs := tapes.tapes.countP (fun t => event (b t))
  (lhs-rhs)+(rhs-lhs)

private theorem chain (e : NonemptyEnumeration A) (a b c d f : A → V) (o : V → Bool) :
    gap e a f o ≤ gap e a b o + gap e b c o + gap e c d o + gap e d f o := by
  simp only [gap]
  omega

/-- One corrupt server's joint wire-and-output view is bounded by four
single-key DPF advantages: two output rings in each evaluator rotation.
The generator and word-resharing transitions are exact. Fixed local auxiliary
data and a later computation using these local outputs can be incorporated
in `event`. This reduction requires private pairwise channels and independent
per-rotation masks, per-key coins, and resharing coins. Separate per-lane DPF
security gives computational privacy when the reduction and observer are
efficient. It does not assert a simulation of the rest of Get. -/
theorem wire_privacy (e : NonemptyEnumeration (LookupTape T W)) (party : Party)
    (q : RSS (Tag p)) (rows : List (Row p w))
    (dealerWords : Front T W × ((j : Lane) → j.Coin T W) → Word w × Word w)
    (event : WireView T W → Bool) :
    let l := components party q
    let rs := localRows party rows
    let loss := fun j => gap e (challenge T W j false party l rs (total q))
                               (challenge T W j true party l rs (total q)) event
    gap e (real T W party q rows dealerWords) (simulate T W party l rs) event ≤
      loss .leftTag + loss .leftWord + loss .rightTag + loss .rightWord := by
  let H i := hybrid T W i party (components party q) (localRows party rows) (total q)
  have start := (real_eq_hybrid_zero T W party q rows dealerWords).eventCount_eq
    e.tapes e.tapes e.nodup e.nodup e.complete e.complete event
  have final : simulate T W party (components party q) (localRows party rows) = H 4 :=
    funext fun t => (hybrid_four T W party _ _ (total q) t).symm
  simp only [challenge_old, challenge_new, Lane.ord, final]
  have h := chain e (H 0) (H 1) (H 2) (H 3) (H 4) event
  unfold gap at h ⊢
  rw [start]
  exact h

end Shark.StashDPF
