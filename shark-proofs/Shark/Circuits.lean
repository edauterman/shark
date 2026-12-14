import Shark.Games

/-! A cost model. Lean functions carry no running time, so cost is attached
    to a syntactic object: a circuit over a declared basis of gates, each with
    a declared cost. A function is cheap when some small circuit computes it.

    Hard-wired constants are free, which makes the model non-uniform. Wires
    carry values of any type, so the basis decides what a circuit may do with
    an abstract value such as a DPF key.

    The only operations that never cost anything are the circuit type's own:
    composition, pairing, the two projections, constants, reading a bundle at
    a fixed position and forming a bundle. Everything else is a gate of the
    basis and is charged its cost (`gates_le_size`). No statement in this
    development asks a basis for a gate of cost zero. -/
namespace Shark.Circuits
open Tags (acceptProbability)
open PrimitiveCalls (Law)
open ConcreteSecurity (bit)
open Games

structure Basis where
  Gate : (A B : Type) → [Shape A] → [Shape B] → Type
  eval : {A B : Type} → [Shape A] → [Shape B] → Gate A B → A → B
  cost : {A B : Type} → [Shape A] → [Shape B] → Gate A B → Nat

/-- Straight-line programs. A value is computed once and may be used many
    times through `pair`, so `size` counts each gate application once.
    Endpoints carry their own shapes. In particular the intermediate
    representation of `comp` must match on both sides, even when the
    Lean value types agree. -/
inductive Circuit (base : Basis) : (A B : Type) → [Shape A] → [Shape B] → Type 1 where
  | id {A : Type} [Shape A] : Circuit base A A
  | comp {A B C : Type} [Shape A] [Shape B] [Shape C] (f : Circuit base A B) (g : Circuit base B C) : Circuit base A C
  | pair {A B C : Type} [Shape A] [Shape B] [Shape C] (f : Circuit base A B) (g : Circuit base A C) : Circuit base A (B × C)
  | fst {A B : Type} [Shape A] [Shape B] : Circuit base (A × B) A
  | snd {A B : Type} [Shape A] [Shape B] : Circuit base (A × B) B
  | const {A B : Type} [Shape A] [Shape B] (b : B) : Circuit base A B
  | gate {A B : Type} [Shape A] [Shape B] (g : base.Gate A B) : Circuit base A B
  /-- Read one wire of a bundle at a fixed position. -/
  | app {I B : Type} [Shape B] (i : I) : Circuit base (I → B) B
  /-- Bundle one sub-circuit per position. Its size is the sum of theirs. -/
  | pi {A B : Type} [Shape A] [Shape B] {n : Nat} (f : Fin n → Circuit base A B) : Circuit base A (Fin n → B)

namespace Circuit
variable {base : Basis}

def eval : {A B : Type} → [Shape A] → [Shape B] → Circuit base A B → A → B
  | _, _, _, _, @Circuit.id _ _ _, a => a
  | _, _, _, _, @Circuit.comp _ _ _ _ _ _ _ f g, a => g.eval (f.eval a)
  | _, _, _, _, @Circuit.pair _ _ _ _ _ _ _ f g, a => (f.eval a, g.eval a)
  | _, _, _, _, @Circuit.fst _ _ _ _ _, a => a.1
  | _, _, _, _, @Circuit.snd _ _ _ _ _, a => a.2
  | _, _, _, _, @Circuit.const _ _ _ _ _ b, _ => b
  | _, _, _, _, @Circuit.gate _ _ _ _ _ g, a => base.eval g a
  | _, _, _, _, @Circuit.app _ _ _ _ i, a => a i
  | _, _, _, _, @Circuit.pi _ _ _ _ _ _ f, a => fun i => (f i).eval a

/-- Total cost of the gates. Wiring and constants are free. -/
def size : {A B : Type} → [Shape A] → [Shape B] → Circuit base A B → Nat
  | _, _, _, _, @Circuit.id _ _ _ => 0
  | _, _, _, _, @Circuit.comp _ _ _ _ _ _ _ f g => f.size + g.size
  | _, _, _, _, @Circuit.pair _ _ _ _ _ _ _ f g => f.size + g.size
  | _, _, _, _, @Circuit.fst _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.snd _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.const _ _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.gate _ _ _ _ _ g => base.cost g
  | _, _, _, _, @Circuit.app _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.pi _ _ _ _ _ n f => ((List.finRange n).map fun i => (f i).size).sum

/-- The number of gate occurrences. A bundle counts every entry. -/
def gates : {A B : Type} → [Shape A] → [Shape B] → Circuit base A B → Nat
  | _, _, _, _, @Circuit.id _ _ _ => 0
  | _, _, _, _, @Circuit.comp _ _ _ _ _ _ _ f g => f.gates + g.gates
  | _, _, _, _, @Circuit.pair _ _ _ _ _ _ _ f g => f.gates + g.gates
  | _, _, _, _, @Circuit.fst _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.snd _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.const _ _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.gate _ _ _ _ _ _ => 1
  | _, _, _, _, @Circuit.app _ _ _ _ _ => 0
  | _, _, _, _, @Circuit.pi _ _ _ _ _ n f => ((List.finRange n).map fun i => (f i).gates).sum

private theorem sum_le_sum (xs : List X) (f g : X → Nat) (h : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x) ih

/-- In a basis whose gates each cost at least one unit, the size of a circuit
    bounds its number of gates. A circuit of size zero then contains no gate:
    it only composes, pairs, projects, bundles and hard-wires constants. -/
theorem gates_le_size (positive : ∀ {A B : Type} [Shape A] [Shape B] (g : base.Gate A B), 1 ≤ base.cost g) :
    {A B : Type} → [Shape A] → [Shape B] → (C : Circuit base A B) → C.gates ≤ C.size
  | _, _, _, _, @Circuit.id _ _ _ => Nat.le_refl _
  | _, _, _, _, @Circuit.comp _ _ _ _ _ _ _ f g => Nat.add_le_add (gates_le_size positive f) (gates_le_size positive g)
  | _, _, _, _, @Circuit.pair _ _ _ _ _ _ _ f g => Nat.add_le_add (gates_le_size positive f) (gates_le_size positive g)
  | _, _, _, _, @Circuit.fst _ _ _ _ _ => Nat.le_refl _
  | _, _, _, _, @Circuit.snd _ _ _ _ _ => Nat.le_refl _
  | _, _, _, _, @Circuit.const _ _ _ _ _ _ => Nat.le_refl _
  | _, _, _, _, @Circuit.gate _ _ _ _ _ g => positive g
  | _, _, _, _, @Circuit.app _ _ _ _ _ => Nat.le_refl _
  | _, _, _, _, @Circuit.pi _ _ _ _ _ n f =>
    sum_le_sum (List.finRange n) (fun i => (f i).gates) (fun i => (f i).size)
      (fun i => gates_le_size positive (f i))

end Circuit

/-- `f` has a circuit of size at most `s` over the basis. -/
def Computable (base : Basis) (s : Nat) {A B : Type} [Shape A] [Shape B] (f : A → B) : Prop :=
  ∃ C : Circuit base A B, C.eval = f ∧ C.size ≤ s

theorem Computable.mono {A B : Type} [Shape A] [Shape B] {base : Basis} {f : A → B} (h : Computable base s f) (le : s ≤ s') :
    Computable base s' f := by
  obtain ⟨C, e, b⟩ := h
  exact ⟨C, e, Nat.le_trans b le⟩

theorem Computable.comp {A B C : Type} [Shape A] [Shape B] [Shape C] {base : Basis} {f : A → B} {g : B → C}
    (hf : Computable base s f) (hg : Computable base s' g) :
    Computable base (s + s') (fun a => g (f a)) := by
  obtain ⟨F, ef, bf⟩ := hf
  obtain ⟨G, eg, bg⟩ := hg
  refine ⟨.comp F G, ?_, Nat.add_le_add bf bg⟩
  funext a
  simp only [Circuit.eval, ef, eg]

theorem Computable.const {A B : Type} [Shape A] [Shape B] (base : Basis) (b : B) : Computable base 0 (fun _ : A => b) :=
  ⟨.const b, rfl, Nat.le_refl 0⟩

/-- Polynomially bounded in the security parameter. -/
def Polynomial (s : Nat → Nat) : Prop := ∃ a z : Nat, ∀ l, s l ≤ a * (l+1)^z

theorem Polynomial.add {s t : Nat → Nat} (hs : Polynomial s) (ht : Polynomial t) :
    Polynomial (fun l => s l + t l) := by
  obtain ⟨a, z, ha⟩ := hs
  obtain ⟨b, y, hb⟩ := ht
  refine ⟨a + b, max z y, fun l => ?_⟩
  have pos : 0 < l + 1 := Nat.succ_pos l
  have pz : (l+1)^z ≤ (l+1)^(max z y) := Nat.pow_le_pow_right pos (Nat.le_max_left z y)
  have py : (l+1)^y ≤ (l+1)^(max z y) := Nat.pow_le_pow_right pos (Nat.le_max_right z y)
  calc s l + t l ≤ a * (l+1)^z + b * (l+1)^y := Nat.add_le_add (ha l) (hb l)
    _ ≤ a * (l+1)^(max z y) + b * (l+1)^(max z y) :=
        Nat.add_le_add (Nat.mul_le_mul_left a pz) (Nat.mul_le_mul_left b py)
    _ = (a + b) * (l+1)^(max z y) := (Nat.add_mul a b _).symm

/-! ### An example basis: NAND gates and reading one bit of a word -/

inductive BoolGate : (A B : Type) → [Shape A] → [Shape B] → Type where
  | nand : BoolGate (Bool × Bool) Bool
  | bit (n : Nat) (i : Fin n) : BoolGate (BitVec n) Bool

def BoolGate.eval : {A B : Type} → [Shape A] → [Shape B] → BoolGate A B → A → B
  | _, _, _, _, .nand, x => !(x.1 && x.2)
  | _, _, _, _, .bit _ i, v => v.getLsbD i.val

def boolean : Basis := ⟨BoolGate, BoolGate.eval, fun _ => 1⟩

/-! ### Hardness against bounded circuits -/

/-- Probability that a predicate holds on a uniform draw. -/
def prob (e : NonemptyEnumeration A) (p : A → Bool) : Rat :=
  (e.tapes.countP p : Rat) / (e.tapes.length : Rat)

/-- No circuit of size at most `S` tells an expanded seed from a uniform stream
    with advantage above `eps`. -/
def PRGHard {Z : Type} [Shape Z] (seeds : NonemptyEnumeration Sd) (streams : NonemptyEnumeration Z) (G : Sd → Z)
    (base : Basis) (S : Nat) (eps : Rat) : Prop :=
  ∀ C : Circuit base Z Bool, C.size ≤ S →
    (prob seeds (fun s => C.eval (G s)) - prob streams (fun z => C.eval z)).abs ≤ eps

/-- No circuit of size at most `S` tells the table of a keyed function from a
    uniform table with advantage above `eps`. -/
def PRFHard {Tab : Type} [Shape Tab] (keys : NonemptyEnumeration Key) (tables : NonemptyEnumeration Tab) (F : Key → Tab)
    (base : Basis) (S : Nat) (eps : Rat) : Prop :=
  ∀ C : Circuit base Tab Bool, C.size ≤ S →
    (prob keys (fun k => C.eval (F k)) - prob tables (fun t => C.eval t)).abs ≤ eps

/-- For every pair of points, no circuit of size at most `S` tells which of
    them one evaluator's key was generated for with advantage above `eps`. -/
def DPFHard {X Y : Type} [DecidableEq X] [Add Y] [OfNat Y 0] [OfNat Y 1]
    (Sc : StashDPF.Scheme X Y) (side : StashDPF.Side) (gen : NonemptyEnumeration Sc.Coins)
    (base : Basis) (S : Nat) (eps : Rat) : Prop :=
  ∀ (x0 x1 : X) (C : Circuit base Sc.Key Bool), C.size ≤ S →
    (prob gen (fun c => C.eval (StashDPF.selectKey side (Sc.gen x0 c))) -
     prob gen (fun c => C.eval (StashDPF.selectKey side (Sc.gen x1 c)))).abs ≤ eps

private theorem sum_div (xs : List X) (f : X → Nat) (d : Rat) :
    (xs.map fun x => (f x : Rat)/d).sum = ((xs.map f).sum : Rat)/d := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add, ih]
    simp only [Rat.div_def, Rat.add_mul]

/-- A randomized experiment is the average of its fixed-coin experiments. -/
theorem accept_mean (g : NonemptyEnumeration A) (c : NonemptyEnumeration R)
    (s : A → V) (t : R → V → Bool) :
    acceptProbability g c s t = (Law.uniform c).mean (fun r => prob g (fun a => t r (s a))) := by
  simp only [acceptProbability, Law.uniform, Law.mean, prob, sum_div]
  simp only [Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  grind only

private theorem count_bit (xs : List X) (f : X → Bool) :
    (xs.map fun x => bit (f x)).sum = (xs.countP f : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, Rat.natCast_add]
    cases hx : f x <;> simp [bit] <;> grind only

theorem mean_bit (e : NonemptyEnumeration A) (p : A → Bool) :
    (Law.uniform e).mean (fun a => bit (p a)) = prob e p := by
  simp only [Law.mean, Law.uniform, prob, count_bit]

/-- Hardness against deterministic circuits covers every randomized adversary
    whose behaviour on each fixed coin is such a circuit. -/
theorem prf_average {Tab : Type} [Shape Tab] {keys : NonemptyEnumeration Key} {tables : NonemptyEnumeration Tab}
    {F : Key → Tab} {base : Basis} (h : PRFHard keys tables F base S eps)
    (A : PRFAdversary Tab) (small : ∀ r, Computable base S (A.test r)) :
    prfAdvantage keys tables F A ≤ eps := by
  unfold prfAdvantage
  rw [accept_mean, accept_mean]
  apply Law.mean_bound
  intro r
  obtain ⟨C, hC, hs⟩ := small r
  have b := h C hs
  rw [hC] at b
  exact b

theorem dpf_average {X Y : Type} [DecidableEq X] [Add Y] [OfNat Y 0] [OfNat Y 1]
    {Sc : StashDPF.Scheme X Y} {side : StashDPF.Side} {gen : NonemptyEnumeration Sc.Coins}
    {base : Basis} (h : DPFHard Sc side gen base S eps)
    (A : DPFAdversary X Sc.Key) (small : ∀ r, Computable base S (A.guess r)) :
    dpfAdvantage Sc side gen A ≤ eps := by
  unfold dpfAdvantage
  rw [accept_mean, accept_mean]
  apply Law.mean_bound
  intro r
  obtain ⟨C, hC, hs⟩ := small r
  have b := h (A.points r).1 (A.points r).2 C hs
  rw [hC] at b
  exact b

/-- A distinguisher that averages bounded circuits over three independent
    sources of coins. -/
theorem prg_average {Z : Type} [Shape Z] {seeds : NonemptyEnumeration Sd} {streams : NonemptyEnumeration Z} {G : Sd → Z}
    {base : Basis} (h : PRGHard seeds streams G base S eps)
    (L1 : Law O1) (L2 : Law O2) (L3 : Law O3) (d : O1 → O2 → O3 → Z → Bool) (D : Z → Rat)
    (hD : ∀ z, D z = L1.mean fun a => L2.mean fun b => L3.mean fun c => bit (d a b c z))
    (small : ∀ a b c, Computable base S (d a b c)) :
    prgAdvantage seeds streams G D ≤ eps := by
  have swap (P : Law Z) : P.mean D =
      L1.mean fun a => L2.mean fun b => L3.mean fun c => P.mean fun z => bit (d a b c z) := by
    rw [show D = fun z => L1.mean fun a => L2.mean fun b => L3.mean fun c => bit (d a b c z) from
      funext hD, ConcreteSecurity.mean_swap P L1]
    refine congrArg L1.mean (funext fun a => ?_)
    rw [ConcreteSecurity.mean_swap P L2]
    exact congrArg L2.mean (funext fun b => ConcreteSecurity.mean_swap P L3 _)
  unfold prgAdvantage
  rw [swap, swap]
  apply Law.mean_bound; intro a
  apply Law.mean_bound; intro b
  apply Law.mean_bound; intro c
  obtain ⟨C, hC, hs⟩ := small a b c
  have bound := h C hs
  rw [hC] at bound
  rw [PrimitiveBoundary.mean_map, mean_bit, mean_bit]
  exact bound

/-! ### The assumption records of `Games`, instantiated with bounded circuits -/

def prgSecurity {Z : Type} [Shape Z] {seeds : NonemptyEnumeration Sd} {streams : NonemptyEnumeration Z} {G : Sd → Z}
    {base : Basis} (h : PRGHard seeds streams G base S eps) : PRGSecurity seeds streams G where
  admits D := ∃ (O1 O2 O3 : Type) (L1 : Law O1) (L2 : Law O2) (L3 : Law O3)
    (d : O1 → O2 → O3 → Z → Bool),
    (∀ z, D z = L1.mean fun a => L2.mean fun b => L3.mean fun c => bit (d a b c z)) ∧
    ∀ a b c, Computable base S (d a b c)
  rate := eps
  secure D hD := by
    obtain ⟨_, _, _, L1, L2, L3, d, eq, small⟩ := hD
    exact prg_average h L1 L2 L3 d D eq small

/-- Adversaries whose every fixed-coin test is a circuit of size at most `S`. -/
def Small (base : Basis) (S : Nat) {Tab : Type} [Shape Tab] (A : PRFAdversary Tab) : Prop :=
  ∀ r, Computable base S (A.test r)

def prfSecurity {Tab : Type} [Shape Tab] {keys : NonemptyEnumeration Key} {tables : NonemptyEnumeration Tab} {F : Key → Tab}
    {base : Basis} (h : PRFHard keys tables F base S eps) : PRFSecurity keys tables F where
  admits A := Small base S A
  rate := eps
  secure A hA := prf_average h A hA

def dpfSecurity {T : StashDPF.Scheme (StashDPF.Tag p) (StashDPF.Tag p)}
    {W : StashDPF.Scheme (StashDPF.Tag p) (StashDPF.Word w)}
    {genT : NonemptyEnumeration T.Coins} {genW : NonemptyEnumeration W.Coins} {base : Basis}
    (hT : ∀ side, DPFHard T side genT base S eps) (hW : ∀ side, DPFHard W side genW base S eps) :
    DPFSecurity T W where
  tagCoins := genT
  wordCoins := genW
  tagAdmits _ A := ∀ r, Computable base S (A.guess r)
  wordAdmits _ A := ∀ r, Computable base S (A.guess r)
  rate := eps
  tag side A hA := dpf_average (hT side) A hA
  word side A hA := dpf_average (hW side) A hA

theorem dpfSecurity_admits {T : StashDPF.Scheme (StashDPF.Tag p) (StashDPF.Tag p)}
    {W : StashDPF.Scheme (StashDPF.Tag p) (StashDPF.Word w)}
    {genT : NonemptyEnumeration T.Coins} {genW : NonemptyEnumeration W.Coins} {base : Basis}
    (hT : ∀ side, DPFHard T side genT base S eps) (hW : ∀ side, DPFHard W side genW base S eps)
    (l : StashDPF.Lane) (A : DPFAdversary (StashDPF.Tag p) (l.Key T W))
    (small : ∀ r, Computable base S (A.guess r)) : (dpfSecurity hT hW).admits l A := by
  cases l <;> exact small

end Shark.Circuits
