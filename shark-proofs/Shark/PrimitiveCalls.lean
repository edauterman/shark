import Shark.Finite

/-! Adaptive composition for local primitive calls. Each replacement
    challenges a single primitive invocation. The caller keeps its state,
    and chooses further calls after seeing the previous answer. -/
namespace Shark.PrimitiveCalls

/-- Each entry has equal weight. Repetitions encode multiplicity. -/
structure Law (A : Type) where
  samples : List A
  positive : 0 < samples.length

namespace Law

def uniform (e : NonemptyEnumeration A) : Law A := ⟨e.tapes, e.positive⟩
def map (g : Law A) (f : A → B) : Law B := ⟨g.samples.map f, by simpa using g.positive⟩
def pair (a : Law A) (b : Law B) : Law (A × B) :=
  ⟨a.samples.flatMap (fun x => b.samples.map (x, ·)), by
    simpa only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat] using
      Nat.mul_pos a.positive b.positive⟩

def mean (g : Law A) (f : A → Rat) : Rat := (g.samples.map f).sum / g.samples.length

private theorem sum_const (xs : List A) (c : Rat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, ih]; grind only

theorem mean_const (g : Law A) (c : Rat) : g.mean (fun _ => c) = c := by
  have pos : (0 : Rat) < g.samples.length := by exact_mod_cast g.positive
  rw [mean, sum_const, Rat.mul_comm, Rat.mul_div_cancel (Rat.ne_of_gt pos)]

private theorem sum_le (xs : List A) (f g : A → Rat) (e : Rat) (h : ∀ a, f a ≤ g a + e) :
    (xs.map f).sum ≤ (xs.map g).sum + (xs.length : Rat) * e := by
  induction xs with
  | nil => simp; grind only
  | cons x tail ih =>
    have hx := h x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
    grind only

private theorem mean_le (g : Law A) (f h : A → Rat) (e : Rat) (bound : ∀ a, f a ≤ h a + e) :
    g.mean f ≤ g.mean h + e := by
  have hsum := sum_le g.samples f h e bound
  have pos : (0 : Rat) < g.samples.length := by exact_mod_cast g.positive
  apply Rat.le_of_mul_le_mul_right _ pos
  unfold mean
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt pos), Rat.div_mul_cancel (Rat.ne_of_gt pos),
    Rat.mul_comm e]
  exact hsum

theorem mean_bound (g : Law A) (f h : A → Rat) (e : Rat) (bound : ∀ a, (f a - h a).abs ≤ e) :
    (g.mean f - g.mean h).abs ≤ e := by
  have both (a : A) : f a ≤ h a + e ∧ h a ≤ f a + e := by
    have ha := bound a
    unfold Rat.abs at ha
    split at ha <;> grind only
  have forward := mean_le g f h e fun a => (both a).1
  have reverse := mean_le g h f e fun a => (both a).2
  unfold Rat.abs
  split <;> grind only

theorem mean_mono (g : Law A) (f h : A → Rat) (bounded : ∀ a, f a ≤ h a) :
    g.mean f ≤ g.mean h := by
  have h' := mean_le g f h 0 (fun a => by simpa only [Rat.add_zero] using bounded a)
  simpa only [Rat.add_zero] using h'

end Law

abbrev Kernel (Q : Type) (A : Q → Type) := (q : Q) → Law (A q)

/-- The answer type depends on the call. A closure carries any prior caller
    state, including the public transcript and all legitimately held shares. -/
inductive Program (Q : Type) (A : Q → Type) (V : Type) : Nat → Type
  | done {depth} (output : V) : Program Q A V depth
  | call {depth} (q : Q) (next : A q → Program Q A V depth) : Program Q A V (depth+1)

def run (kernel : Kernel Q A) (test : V → Bool) : {d : Nat} → Program Q A V d → Rat
  | _, .done v => if test v then 1 else 0
  | _, .call q next => (kernel q).mean fun a => run kernel test (next a)

theorem run_probability (kernel : Kernel Q A) (test : V → Bool) (p : Program Q A V d) :
    0 ≤ run kernel test p ∧ run kernel test p ≤ 1 := by
  induction p with
  | done v => simp only [run]; split <;> grind only
  | call q next ih =>
    have lo := (kernel q).mean_mono (fun _ => 0) _ fun a => (ih a).1
    have hi := (kernel q).mean_mono _ (fun _ => 1) fun a => (ih a).2
    rw [run]
    exact ⟨by simpa only [Law.mean_const] using lo, by simpa only [Law.mean_const] using hi⟩

/-- Explicit single-call distinguishing test. It receives only the primitive
    answer. All later interactions and the final observer run in its closure. -/
def continuationTest (ideal : Kernel Q A) (test : V → Bool) {q : Q}
    (next : A q → Program Q A V depth) (a : A q) : Rat :=
  run ideal test (next a)

def localAdvantage (real ideal : Kernel Q A) (test : V → Bool) (q : Q)
    (next : A q → Program Q A V depth) : Rat :=
  ((real q).mean (continuationTest ideal test next) -
   (ideal q).mean (continuationTest ideal test next)).abs

/-- The premise requires bounds only for the single-call challenges that
    arise in this caller, including the continuation on every possible answer. -/
def LocalBounds (real ideal : Kernel Q A) (test : V → Bool) (error : Nat → Rat) :
    {d : Nat} → Program Q A V d → Prop
  | _, .done _ => True
  | d+1, .call q next => localAdvantage real ideal test q next ≤ error d ∧
      ∀ a, LocalBounds real ideal test error (next a)

def budget (error : Nat → Rat) : Nat → Rat
  | 0 => 0
  | d+1 => budget error d + error d

theorem sequential_bound (real ideal : Kernel Q A) (test : V → Bool) (error : Nat → Rat)
    (nonnegative : ∀ d, 0 ≤ error d) (p : Program Q A V d)
    (localBounds : LocalBounds real ideal test error p) :
    (run real test p - run ideal test p).abs ≤ budget error d := by
  induction p with
  | @done d v =>
    clear localBounds
    have pos : 0 ≤ budget error d := by
      induction d with
      | zero => exact Rat.le_refl
      | succ d ih => have h := nonnegative d; simp only [budget]; grind only
    simpa only [run, Rat.sub_self, Rat.abs_zero] using pos
  | @call d q next ih =>
    obtain ⟨hcall, hnext⟩ := localBounds
    let x := (real q).mean (fun a => run real test (next a))
    let y := (real q).mean (fun a => run ideal test (next a))
    let z := (ideal q).mean (fun a => run ideal test (next a))
    have step : (x-y).abs ≤ budget error d :=
      Law.mean_bound _ _ _ _ fun a => ih a (hnext a)
    change (y-z).abs ≤ error d at hcall
    change (x-z).abs ≤ budget error d + error d
    have triangle : (x-z).abs ≤ (x-y).abs + (y-z).abs := by
      unfold Rat.abs
      split <;> split <;> split <;> grind only
    grind only

/-- The two data servers provide their existing key and argument shares. -/
structure GoldInput (F : Type) where
  key : F × F
  argument : F × F

structure GoldAnswer (F W : Type) where
  shares : F × F
  observed : W

variable {Stream : Type}

inductive GoldLeak (F : Type)
  | dealer
  | data (keyShare inputShare outputShare : F)

/-- Gold's opaque arithmetic subprotocol is tasked with realizing only this
    functionality. The caller gets the two private outputs at their owners;
    the wire simulator receives just the corrupt provider's local interface. -/
def idealGold [Add F] [Sub F] (role : ShareRole) (prf : F → F → F)
    (masks : NonemptyEnumeration F) (coins : Law C) (wire : GoldLeak F → C → W)
    (q : GoldInput F) : Law (GoldAnswer F W) :=
  ((Law.uniform masks).pair coins).map fun (u, c) =>
    let other := prf (q.key.1 + q.key.2) (q.argument.1 + q.argument.2) - u
    let leak := match role with
      | .shuffler => .dealer
      | .first => .data q.key.1 q.argument.1 u
      | .second => .data q.key.2 q.argument.2 other
    ⟨(u, other), wire leak c⟩

/-- One challenge covers all uses of a fresh *hidden* edge seed. The caller
    reuses the returned stream for every coordinate derived from that seed. -/
def seededStream (seeds : NonemptyEnumeration Seed) (expand : Seed → Stream) : Law Stream :=
  (Law.uniform seeds).map expand

def independentStream (streams : NonemptyEnumeration Stream) : Law Stream := Law.uniform streams

structure TransportAnswer (M W : Type) where
  delivered : M
  observed : W

/-- Private transport to an honest recipient. The recipient gets its message.
    An observer of the channel sees a simulated wire view from public headers. -/
def idealTransport (coins : Law C) (wire : H → C → W) (header : H) (message : M) :
    Law (TransportAnswer M W) :=
  coins.map fun c => ⟨message, wire header c⟩

inductive Query (F Edge Header M : Type)
  | gold (input : GoldInput F)
  | hiddenStream (edge : Edge)
  | privateSend (header : Header) (message : M)

def Answer (Stream GW TW : Type) : Query F Edge Header M → Type
  | .gold _ => GoldAnswer F GW
  | .hiddenStream _ => Stream
  | .privateSend _ _ => TransportAnswer M TW

def kernel (gold : GoldInput F → Law (GoldAnswer F GW)) (stream : Edge → Law Stream)
    (send : Header → M → Law (TransportAnswer M TW)) :
    Kernel (Query F Edge Header M) (Answer Stream GW TW)
  | .gold input => gold input
  | .hiddenStream edge => stream edge
  | .privateSend header msg => send header msg

end Shark.PrimitiveCalls
