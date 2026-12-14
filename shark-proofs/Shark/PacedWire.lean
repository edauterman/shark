import Shark.Archive
import Shark.PrimitiveCalls
import Shark.Tags

namespace Shark.PacedWire
open PrimitiveCalls (Law)

private def truth (b : Bool) : Rat := if b then 1 else 0

private theorem map_mean (g : Law A) (f : A → B) (t : B → Rat) :
    (g.map f).mean t = g.mean (fun a => t (f a)) := by
  simp [Law.map,Law.mean,List.map_map,Function.comp_def]

private theorem sum_div (xs : List X) (f : X → Rat) (d : Rat) :
    (xs.map (fun x => f x / d)).sum = (xs.map f).sum / d := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [Rat.div_def,Rat.add_mul]

private theorem pair_mean (a : Law A) (b : Law B) (f : A × B → Rat) :
    (a.pair b).mean f = a.mean (fun x => b.mean (fun y => f (x,y))) := by
  have rows (xs : List A) :
      ((xs.flatMap fun x => b.samples.map (x,·)).map f).sum =
        (xs.map fun x => (b.samples.map fun y => f (x,y)).sum).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.sum_append,ih,List.map_map,Function.comp_def]
  simp only [Law.mean,Law.pair,rows,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,sum_div]
  simp only [Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev,Rat.mul_assoc]

private theorem commute (a : Law A) (b : Law B) (f : A → B → Rat) :
    a.mean (fun x => b.mean (f x)) = b.mean (fun y => a.mean fun x => f x y) := by
  have sumAdd (xs : List B) (g h : B → Rat) :
      (xs.map (fun y => g y + h y)).sum = (xs.map g).sum + (xs.map h).sum := by
    induction xs with
    | nil => simp [Rat.zero_add]
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,ih]; grind only
  have zeros (ys : List B) : (ys.map fun _ => (0:Rat)).sum = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih,Rat.zero_add]
  have swap (xs : List A) :
      (xs.map fun x => (b.samples.map (f x)).sum).sum =
      (b.samples.map fun y => (xs.map fun x => f x y).sum).sum := by
    induction xs with
    | nil => simp [zeros]
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,sumAdd]
  simp only [Law.mean,sum_div]
  rw [swap]
  simp only [Rat.div_def,Rat.mul_assoc]
  rw [Rat.mul_comm ((b.samples.length : Rat)⁻¹) ((a.samples.length : Rat)⁻¹)]

/-- An invocation names one store and one refresh interval. The public list
orders those independent invocations. Each answer carries its invocation's
type, so metadata and data stores may have different transcript formats. -/
abbrev Invocation (cfg : Fin n → Archive.Store) := (s : Fin n) × Fin (cfg s).epochs
abbrev Packed (V : Q → Type) := (q : Q) × V q
abbrev Kernel (V : Q → Type) := (q : Q) → Law (V q)

variable {Q : Type} {V : Q → Type}

def transcripts (model : Kernel V) : List Q → Law (List (Packed V))
  | [] => ⟨[[]],Nat.zero_lt_one⟩
  | q :: qs => ((model q).pair (transcripts model qs)).map
      (fun (v,tail) => ⟨q,v⟩::tail)

abbrev Prefix (R : Type) (V : Q → Type) := Law (R × List (Packed V))

def start (coins : Law R) : Prefix R V := coins.map fun r => (r,[])
def extend (pre : Prefix R V) (q : Q) (call : Law (V q)) : Prefix R V :=
  (pre.pair call).map fun (p,v) => (p.1,p.2 ++ [⟨q,v⟩])

def score (pre : Prefix R V) (tail : Law (List (Packed V)))
    (test : R → List (Packed V) → Bool) : Rat :=
  pre.mean fun (r,head) => tail.mean fun rest => truth (test r (head++rest))

/-- Randomized local distinguisher. Its coin law is the product of the real
prefix (already containing observer coins) and an independently simulated
suffix. Splice the supplied local challenge transcript into the known slot. -/
def localTest (q : Q) (test : R → List (Packed V) → Bool)
    (coin : (R × List (Packed V)) × List (Packed V)) (challenge : V q) :=
  test coin.1.1 (coin.1.2 ++ ⟨q,challenge⟩ :: coin.2)

def accepts (coins : Law C) (call : Law X) (test : C → X → Bool) :=
  coins.mean fun c => call.mean fun x => truth (test c x)

theorem accepts_enumerated (coins : NonemptyEnumeration C) (tapes : NonemptyEnumeration A)
    (gen : A → X) (test : C → X → Bool) :
    accepts (Law.uniform coins) ((Law.uniform tapes).map gen) test =
      Tags.acceptProbability tapes coins gen test := by
  have indicator (xs : List A) (f : A → Bool) :
      (xs.map (fun a => truth (f a))).sum = (xs.countP f : Rat) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
      cases f x <;> simp only [truth,↓reduceIte,Bool.false_eq_true,Rat.natCast_add] <;> grind only
  have castSum (xs : List C) (f : C → Nat) :
      (xs.map (fun x => (f x : Rat))).sum = ((xs.map f).sum : Rat) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]
  simp only [accepts,map_mean]
  simp only [Law.uniform,Law.mean,indicator,sum_div,castSum,Tags.acceptProbability]
  simp only [Rat.div_def,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_assoc]
  rw [Rat.mul_comm ((tapes.tapes.length : Rat)⁻¹) ((coins.tapes.length : Rat)⁻¹)]

/-- Even when auxiliary transcript values repeat, their sampling indices
are uniform and distinguishable coins of the randomized local observer. -/
def indices (law : Law X) : NonemptyEnumeration (Fin law.samples.length) :=
  ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange,by simpa using law.positive⟩

theorem indexed_law (law : Law X) :
    (Law.uniform (indices law)).map law.samples.get = law := by
  cases law with
  | mk xs pos =>
    change Law.mk ((List.finRange xs.length).map xs.get) _ = Law.mk xs _
    congr 1
    apply List.ext_getElem <;> simp

theorem accepts_indexed (coins : Law C) (call : Law X) (test : C → X → Bool) :
    accepts coins call test = Tags.acceptProbability (indices call) (indices coins) call.samples.get
      (fun i => test (coins.samples.get i)) := by
  rw [← accepts_enumerated, indexed_law]
  unfold accepts
  conv => lhs; rw [← indexed_law coins, map_mean]

private theorem cons_step (pre : Prefix R V) (q : Q) (qs : List Q) (model : Kernel V)
    (test : R → List (Packed V) → Bool) :
    score pre (transcripts model (q::qs)) test =
      score (extend pre q (model q)) (transcripts model qs) test := by
  simp only [score,transcripts,map_mean,pair_mean,extend,List.append_assoc,List.cons_append,List.nil_append]

private theorem splice (pre : Prefix R V) (q : Q) (call : Law (V q))
    (tail : Law (List (Packed V))) (test : R → List (Packed V) → Bool) :
    score (extend pre q call) tail test =
      accepts (pre.pair tail) call (localTest q test) := by
  simp only [score,extend,map_mean,pair_mean,accepts,localTest,List.append_assoc,
    List.cons_append,List.nil_append]
  apply congrArg pre.mean; funext p
  exact commute call tail _

/-- Sum the actual randomized single-invocation distinguishing advantages.
Prefix generation uses the real kernel and suffix generation the simulated
one. All invocations use independent coins; the static provider is fixed
when choosing these two kernels. -/
def losses (real sim : Kernel V) (test : R → List (Packed V) → Bool) :
    List Q → Prefix R V → Rat
  | [], _ => 0
  | q::qs, pre =>
    let coins := pre.pair (transcripts sim qs)
    (accepts coins (real q) (localTest q test) -
      accepts coins (sim q) (localTest q test)).abs +
      losses real sim test qs (extend pre q (real q))

private theorem triangle (a b c : Rat) : (a-c).abs ≤ (b-c).abs + (a-b).abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind only

theorem hybrid_sum (real sim : Kernel V) (test : R → List (Packed V) → Bool)
    (qs : List Q) (pre : Prefix R V) :
    (score pre (transcripts real qs) test - score pre (transcripts sim qs) test).abs ≤
      losses real sim test qs pre := by
  induction qs generalizing pre with
  | nil => simp [transcripts,losses,Rat.sub_self,Rat.abs]
  | cons q qs ih =>
    have h := ih (extend pre q (real q))
    rw [cons_step,cons_step]
    have edge := splice pre q (real q) (transcripts sim qs) test
    have edge' := splice pre q (sim q) (transcripts sim qs) test
    simp only [losses,← edge,← edge']
    exact Rat.le_trans (triangle _ _ _) (Rat.add_le_add_left.mpr h)

/-- Any per-invocation security bounds on the explicit randomized challenge
tests can be added, one term per public invocation. -/
theorem budget_sum (real sim : Kernel V) (test : R → List (Packed V) → Bool)
    (budget : Q → Rat)
    (bounds : ∀ (q : Q) (qs : List Q) (pre : Prefix R V),
      let coins := pre.pair (transcripts sim qs)
      (accepts coins (real q) (localTest q test) -
        accepts coins (sim q) (localTest q test)).abs ≤ budget q)
    (qs : List Q) (pre : Prefix R V) :
    (score pre (transcripts real qs) test - score pre (transcripts sim qs) test).abs ≤
      (qs.map budget).sum := by
  apply Rat.le_trans (hybrid_sum real sim test qs pre)
  induction qs generalizing pre with
  | nil => exact Rat.le_refl
  | cons q qs ih =>
    exact Rat.le_trans (Rat.add_le_add_right.mpr (bounds q qs pre)) (Rat.add_le_add_left.mpr (ih _))

/-- The observed schedule includes the bootstrap phase, per-slot timing,
and ordered ancillary wire traffic. The once-per-epoch order is also public. -/
structure PublicSchedule (cfg : Fin n → Archive.Store) where
  metadata : Archive.Schedule cfg
  order : List (Invocation cfg)
  distinct : order.Nodup

def browse {cfg : Fin n → Archive.Store} {V : Invocation cfg → Type}
    (plan : PublicSchedule cfg) (model : Kernel V) (coins : Law R)
    (observer : R → PublicSchedule cfg → List (Packed V) → Bool) : Rat :=
  score (start coins) (transcripts model plan.order) (fun r => observer r plan)

/-- Start/template-only simulation in the paced wrapper, up to the sum of
the individual block-store reductions. The simulator sees the public schedule
and the background clients' disclosed requests as functions of the leak.
The real page's traces may differ arbitrarily. The equality about scheduling
is an assumption about all traffic from the browser/provider channel. -/
theorem browse_bound {cfg : Fin n → Archive.Store} {V Background : Invocation cfg → Type}
    (leak : Page → Archive.PageLeak) (published : Archive.PageLeak → PublicSchedule cfg)
    (actual : Page → PublicSchedule cfg) (paced : ∀ p, actual p = published (leak p))
    (known : (l : Archive.PageLeak) → (q : Invocation cfg) → Background q)
    (real : Page → Kernel V)
    (sim : (l : Archive.PageLeak) → (q : Invocation cfg) → Background q → Law (V q))
    (coins : Law R) (observer : R → PublicSchedule cfg → List (Packed V) → Bool) (p : Page) :
    let l := leak p
    let ideal := fun q => sim l q (known l q)
    (browse (actual p) (real p) coins observer - browse (published l) ideal coins observer).abs ≤
      losses (real p) ideal (fun r => observer r (published l)) (published l).order (start coins) := by
  dsimp only
  rw [paced p]
  apply hybrid_sum

end Shark.PacedWire
