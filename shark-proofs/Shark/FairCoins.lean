import Shark.Nand
import Shark.Uniform
import Shark.EpochBound

/-! Uniform fair bits and a quantitative interface for sampling structured
    coins. Only the NAND circuit receives credit for computation. An
    enumeration specifies a distribution, never a free sampling operation. -/

namespace Shark.Nand
open Circuits PrimitiveCalls

private def bitEnum : NonemptyEnumeration Bool :=
  ⟨[false, true], by decide, fun b => by cases b <;> decide, by decide⟩

private def prependBit (n : Nat) : Iso (Bool × Bits n) (Bits (n + 1)) where
  toFun p := Fin.cases p.1 p.2
  invFun b := (b 0, fun i => b i.succ)
  left_inv p := by simp
  right_inv b := by funext i; cases i using Fin.cases <;> simp

/-- Each of the `2^n` possible binary tapes occurs once, including the unique
    empty tape at width zero. -/
def fair : (n : Nat) → NonemptyEnumeration (Bits n)
  | 0 => ⟨[Fin.elim0], by simp, fun f => by
      exact List.mem_singleton.mpr (funext fun i => i.elim0), by simp⟩
  | n + 1 => PackedSecurity.enumerate (Uniform.prod bitEnum (fair n)) (prependBit n)

@[simp] theorem fair_length (n : Nat) : (fair n).tapes.length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fair, PackedSecurity.enumerate, Uniform.prod, Law.pair, Law.uniform,
      List.length_map, List.length_flatMap, List.map_const', List.sum_replicate_nat]
    change 2 * (fair n).tapes.length = _
    rw [ih, Nat.pow_succ, Nat.mul_comm]

/-- A sampler for the encoding of a uniform structured tape. It uses
    polynomially many independent bits and NAND gates. Its error holds
    against *every* Boolean test, including unbounded tests. -/
structure Sampler {R : Nat → Type} (coins : ∀ l, NonemptyEnumeration (R l)) {w : Nat → Nat}
    (encode : ∀ l, R l → Bits (w l)) where
  n : Nat → Nat
  poly : Polynomial n
  draw : ∀ l, Net (n l) (w l)
  size : Polynomial (fun l => (draw l).size)
  error : Nat → Rat
  small : EpochBound.NegligibleRate error
  close : ∀ l (f : Bits (w l) → Bool),
    (prob (fair (n l)) (fun r => f ((draw l).run r)) -
     prob (coins l) (fun r => f (encode l r))).abs ≤ error l

/-- Split a uniform tape at a fixed offset. -/
def splitBits (a b : Nat) : Iso (Bits a × Bits b) (Bits (a+b)) where
  toFun p := append p.1 p.2
  invFun z := (fun i => z (i.castAdd b), fun j => z (j.natAdd a))
  left_inv p := by simp
  right_inv z := by funext i; cases i using Fin.addCases <;> simp

theorem mean_append (F : Bits (a+b) → Rat) :
    (Law.uniform (fair (a+b))).mean F =
    (Law.uniform (fair a)).mean fun x => (Law.uniform (fair b)).mean fun y => F (append x y) := by
  rw [← Uniform.mean_iso (Uniform.prod (fair a) (fair b)) _ (splitBits a b) F, Uniform.mean_prod]
  rfl

namespace Sampler
variable {A B : Nat → Type} {ea : ∀ l, NonemptyEnumeration (A l)} {eb : ∀ l, NonemptyEnumeration (B l)}
  {w k : Nat → Nat} {enc : ∀ l, A l → Bits (w l)} {tag : ∀ l, B l → Bits (k l)}

/-- A bijective bit encoding gives an exact sampler with no gates. -/
def ofIso (e : ∀ l, NonemptyEnumeration (A l)) (code : ∀ l, Iso (A l) (Bits (w l)))
    (pw : Polynomial w) : Sampler e (fun l => (code l).toFun) where
  n := w
  poly := pw
  draw _ := .output .input
  size := Polynomial.const 0
  error _ := 0
  small _ _ := ⟨0, fun _ _ => by simp only [Rat.zero_mul]; decide⟩
  close l f := by
    rw [← mean_bit, ← mean_bit, Uniform.mean_iso (e l) (fair (w l)) (code l)
        (fun x => ConcreteSecurity.bit (f x))]
    simp only [Net.run, Pin.run]
    rw [Rat.sub_self, Rat.abs_zero]
    exact Rat.le_refl

/-- Reorganizing a tape by an isomorphism keeps its sampling cost and error. -/
def transport (s : Sampler ea enc) (e : ∀ l, NonemptyEnumeration (B l))
    (iso : ∀ l, Iso (B l) (A l)) :
    Sampler e (fun l x => enc l ((iso l).toFun x)) where
  n := s.n
  poly := s.poly
  draw := s.draw
  size := s.size
  error := s.error
  small := s.small
  close l f := by
    rw [← mean_bit (e l), Uniform.mean_iso (e l) (ea l) (iso l)
      (fun x => ConcreteSecurity.bit (f (enc l x))), mean_bit]
    exact s.close l f

/-- Deterministic postprocessing of sampled bits adds its own gates and
    preserves the statistical error. -/
def post (s : Sampler ea enc) (c : ∀ l, Net (w l) (k l))
    (hc : Polynomial fun l => (c l).size) :
    Sampler ea (fun l x => (c l).run (enc l x)) where
  n := s.n
  poly := s.poly
  draw l := (s.draw l).comp (c l)
  size := by simpa only [Net.size_comp] using s.size.add hc
  error := s.error
  small := s.small
  close l f := by
    simp only [Net.run_comp]
    exact s.close l (fun x => f ((c l).run x))

private theorem triangle {x y z a b : Rat} (h : (x-y).abs ≤ a) (g : (y-z).abs ≤ b) :
    (x-z).abs ≤ a+b := by
  unfold Rat.abs at *
  split at h <;> split at g <;> split <;> grind only

private theorem closeMean (s : Sampler ea enc) (l : Nat) (f : Bits (w l) → Bool) :
    ((Law.uniform (fair (s.n l))).mean (fun r => ConcreteSecurity.bit (f ((s.draw l).run r))) -
      (Law.uniform (ea l)).mean (fun r => ConcreteSecurity.bit (f (enc l r)))).abs ≤ s.error l := by
  rw [mean_bit, mean_bit]
  exact s.close l f

/-- Draw independent tapes on disjoint input wires. The bit counts, gate
    counts and statistical errors all add. -/
def prod (s : Sampler ea enc) (t : Sampler eb tag) :
    Sampler (fun l => Uniform.prod (ea l) (eb l))
      (fun l p => append (enc l p.1) (tag l p.2)) where
  n l := s.n l + t.n l
  poly := s.poly.add t.poly
  draw l := ((s.draw l).rewire fun i => .input (i.castAdd (t.n l))).parallel
      ((t.draw l).rewire fun i => .input (i.natAdd (s.n l)))
  size := by simpa only [Net.size_parallel, Net.size_rewire] using s.size.add t.size
  error l := s.error l + t.error l
  small := EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl) s.small t.small
  close l f := by
    rw [← mean_bit, ← mean_bit, mean_append, Uniform.mean_prod]
    simp only [Net.run_parallel, Net.run_rewire, Pin.run, append_castAdd, append_natAdd]
    have first := Law.mean_bound (Law.uniform (fair (t.n l))) _ _ _ fun y =>
      s.closeMean l (fun x => f (append x ((t.draw l).run y)))
    have second := Law.mean_bound (Law.uniform (ea l)) _ _ _ fun x =>
      t.closeMean l (fun y => f (append (enc l x) y))
    rw [ConcreteSecurity.mean_swap, ConcreteSecurity.mean_swap (Law.uniform (fair (t.n l)))
      (Law.uniform (ea l))] at first
    exact triangle first second

end Sampler

namespace Sampler

/-! ### Finite spaces of arbitrary cardinality

   A circuit that reduces a binary integer modulo the tape count and
   encodes the resulting tape is sufficient. The distributional guarantee
   follows by counting, with no security or pseudorandomness premise.
   The order of the tapes can be chosen to make indexing convenient. -/

variable {n w : Nat}

private theorem tile_count (e : NonemptyEnumeration X) (q : Nat) (hq : 0 < q)
    (g : Fin q × X → Bits n) (inj : Function.Injective g)
    (u : X → Bool) (v : Bits n → Bool) (agree : ∀ z, v (g z) = u z.2) :
    q * e.tapes.countP u ≤ (fair n).tapes.countP v := by
  let rep : NonemptyEnumeration (Fin q) :=
    ⟨List.finRange q, List.nodup_finRange q, List.mem_finRange, by simpa using hq⟩
  let p := Uniform.prod rep e
  have lower : (p.tapes.map g).countP v = q * e.tapes.countP u := by
    have h : v ∘ g = fun z => u z.2 := funext agree
    rw [List.countP_map, h]
    simp [p, Uniform.prod, Law.pair, Law.uniform, List.countP_flatMap,
      Function.comp_def, List.map_const', rep]
  rw [← lower, List.countP_eq_length_filter, List.countP_eq_length_filter]
  have nd : (p.tapes.map g).Nodup := p.nodup.map g (fun _ _ ne eq => ne (inj eq))
  apply (List.filter_sublist.nodup nd).length_le_of_subset
  intro z hz
  exact List.mem_filter.mpr ⟨(fair n).complete _, (List.mem_filter.mp hz).2⟩

private theorem gap_count (N M a b : Nat) (hN : 0 < N) (hM : 0 < M) (ha : a ≤ N)
    (h : M / N * a ≤ b) : (a:Rat) / N - (b:Rat) / M ≤ (N:Rat) / M := by
  have count : M * a ≤ N * b + N * N := by
    have bound : M ≤ N * (M / N) + N := by
      have := Nat.mod_add_div M N
      have := Nat.mod_lt M hN
      omega
    refine Nat.le_trans (Nat.mul_le_mul_right a bound) ?_
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ ha)
  have cmp : (M:Rat) * a ≤ (N:Rat) * b + (N:Rat) * N := by exact_mod_cast count
  have mp := Rat.natCast_pos.mpr hM
  have np := Rat.natCast_pos.mpr hN
  have e₁ := Rat.div_mul_cancel (a := (a:Rat)) (Rat.ne_of_gt np)
  have e₂ := Rat.div_mul_cancel (a := (b:Rat)) (Rat.ne_of_gt mp)
  have e₃ := Rat.div_mul_cancel (a := (N:Rat)) (Rat.ne_of_gt mp)
  apply Rat.le_of_mul_le_mul_right _ mp
  apply Rat.le_of_mul_le_mul_right _ np
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, e₂, e₃, Rat.add_mul, Rat.neg_mul,
    Rat.mul_assoc, Rat.mul_comm (M:Rat) (N:Rat), ← Rat.mul_assoc, e₁,
    Rat.mul_comm (a:Rat), Rat.mul_comm (b:Rat)]
  grind only

private theorem neg_prob (e : NonemptyEnumeration X) (f : X → Bool) :
    prob e (fun x => !(f x)) = 1 - prob e f := by
  have count (xs : List X) : xs.countP (fun x => !(f x)) + xs.countP f = xs.length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      cases h : f a <;> simp [h] <;> omega
  have h : ((e.tapes.countP (fun x => !(f x))) : Rat) + e.tapes.countP f = e.tapes.length := by
    exact_mod_cast count _
  have pos := Rat.natCast_pos.mpr e.positive
  unfold prob
  have v := Rat.div_mul_cancel (a := (e.tapes.countP (fun x => !(f x)) : Rat)) (Rat.ne_of_gt pos)
  have u := Rat.div_mul_cancel (a := (e.tapes.countP f : Rat)) (Rat.ne_of_gt pos)
  have scaled :
      (e.tapes.countP (fun x => !(f x)) : Rat) / e.tapes.length * e.tapes.length =
      (1 - (e.tapes.countP f : Rat) / e.tapes.length) * e.tapes.length := by grind only
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [scaled]; exact Rat.le_refl) pos)
    (Rat.le_of_mul_le_mul_right (by rw [scaled]; exact Rat.le_refl) pos)

/-- A lower bound on every probability suffices for two-sided closeness:
    apply the same bound to the complement event. -/
theorem tiled (e : NonemptyEnumeration X) (en : X → Bits w) (c : Net n w)
    (h : e.tapes.length ≤ 2 ^ n)
    (g : Fin (2 ^ n / e.tapes.length) × X → Bits n) (inj : Function.Injective g)
    (agree : ∀ z, c.run (g z) = en z.2) (test : Bits w → Bool) :
    (prob (fair n) (fun z => test (c.run z)) -
      prob e (fun z => test (en z))).abs ≤ (e.tapes.length : Rat) / ((2^n : Nat) : Rat) := by
  have bound (u : X → Bool) (v : Bits n → Bool) (same : ∀ z, v (g z) = u z.2) :
      prob e u - prob (fair n) v ≤ (e.tapes.length : Rat) / ((2^n : Nat) : Rat) := by
    have cnt := tile_count e _ (Nat.div_pos h e.positive) g inj u v same
    unfold prob
    rw [fair_length]
    exact gap_count _ _ _ _ e.positive (Nat.pow_pos (by decide : 0 < 2)) List.countP_le_length cnt
  have lo := bound (fun z => test (en z)) (fun z => test (c.run z)) (fun z => by rw [agree])
  have hi := bound (fun z => !test (en z)) (fun z => !test (c.run z)) (fun z => by rw [agree])
  rw [neg_prob, neg_prob] at hi
  unfold Rat.abs
  split <;> grind only

/-- Each tape has one preimage in each complete cycle of the rank map. -/
private def tileRank {N M : Nat} (code : X → Fin N) (p : Fin (M/N) × X) : Fin M :=
  ⟨(code p.2).val + N*p.1.val, by
    have h := Nat.le_trans (Nat.mul_le_mul_left N p.1.isLt) (Nat.mul_div_le M N)
    rw [Nat.mul_succ] at h
    have := (code p.2).isLt
    omega⟩

private theorem tile_mod {N M : Nat} (code : X → Fin N) (p : Fin (M/N) × X) :
    (tileRank code p).val % N = (code p.2).val := by
  rw [tileRank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (code p.2).isLt]

private theorem tile_injective {N M : Nat} (positive : 0 < N) (code : Iso X (Fin N)) :
    Function.Injective (tileRank (M := M) code.toFun) := by
  intro a b h
  have second : a.2 = b.2 := by
    have r := congrArg (fun i : Fin M => i.val % N) h
    simp only [tile_mod] at r
    simpa only [code.left_inv] using congrArg code.invFun (Fin.ext r)
  have quotient (p : Fin (M/N) × X) : (tileRank code.toFun p).val / N = p.1.val := by
    rw [tileRank, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt (code.toFun p.2).isLt,
      Nat.zero_add]
  exact Prod.ext (Fin.ext (by rw [← quotient a, ← quotient b, h])) second

/-- Reducing an integer drawn from `n` fair bits modulo the number of
    tapes gives error at most the tape count divided by `2^n`. The proof
    allows any ordering of both finite sets. -/
theorem modulo_bound (e : NonemptyEnumeration X) (en : X → Bits w) (c : Net n w)
    (h : e.tapes.length ≤ 2 ^ n) (rank : Iso X (Fin e.tapes.length))
    (bin : Iso (Bits n) (Fin (2 ^ n)))
    (run : ∀ z, c.run z = en (rank.invFun ⟨(bin.toFun z).val % e.tapes.length,
      Nat.mod_lt _ e.positive⟩)) (test : Bits w → Bool) :
    (prob (fair n) (fun z => test (c.run z)) -
      prob e (fun z => test (en z))).abs ≤ (e.tapes.length : Rat) / ((2^n : Nat) : Rat) := by
  apply tiled e en c h (fun p => bin.invFun (tileRank rank.toFun p))
  · intro a b eq
    apply tile_injective e.positive rank
    simpa only [bin.right_inv] using congrArg bin.toFun eq
  · intro z
    rw [run]
    apply congrArg en
    conv => rhs; rw [← rank.left_inv z.2]
    apply congrArg rank.invFun
    apply Fin.ext
    simp only [bin.right_inv, tile_mod]

/-- `λ²` extra fair bits make the finite-space rounding bound negligible. -/
theorem rounding_small {N k : Nat → Nat} (h : ∀ l, N l ≤ 2^(k l)) :
    EpochBound.NegligibleRate fun l => (N l : Rat) / ((2^(k l + l*l) : Nat) : Rat) := by
  intro d c
  refine ⟨max (d+1) c, fun l hl => ?_⟩
  have hc : c ≤ l := by omega
  have hd : d+1 ≤ l := by omega
  have ls : l ≤ 2^l := Nat.le_of_lt Nat.lt_two_pow_self
  have scale : l^d * c ≤ 2^(l*l) := by
    calc l^d * c ≤ (2^l)^d * 2^l :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ls _) (Nat.le_trans hc ls)
      _ = 2^(l*(d+1)) := by rw [Nat.pow_mul, Nat.pow_succ]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd)
  have count : N l * l^d * c ≤ 2^(k l + l*l) := by
    rw [Nat.mul_assoc, Nat.pow_add]
    exact Nat.mul_le_mul (h l) scale
  have pos : (0:Rat) < ((2^(k l + l*l) : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_comm (c:Rat), ← Rat.mul_assoc, Rat.mul_assoc
    ((N l:Rat) / _), Rat.mul_comm ((l ^ d:Nat):Rat), ← Rat.mul_assoc, Rat.div_mul_cancel
    (Rat.ne_of_gt pos)]
  simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr count

/-- A convenient implementation interface for tapes that are not bit
    vectors, such as field elements and permutations. The caller supplies
    a circuit for modulo and unranking, with polynomially many gates.
    The sampler's bit bound and negligible statistical error follow. -/
def ofRank {R : Nat → Type} (e : ∀ l, NonemptyEnumeration (R l)) {width : Nat → Nat}
    (en : ∀ l, R l → Bits (width l))
    (k : Nat → Nat) (pk : Polynomial k) (h : ∀ l, (e l).tapes.length ≤ 2^(k l))
    (rank : ∀ l, Iso (R l) (Fin (e l).tapes.length))
    (bin : ∀ l, Iso (Bits (k l + l*l)) (Fin (2^(k l + l*l))))
    (c : ∀ l, Net (k l + l*l) (width l)) (pc : Polynomial (fun l => (c l).size))
    (run : ∀ l z, (c l).run z = en l ((rank l).invFun
      ⟨((bin l).toFun z).val % (e l).tapes.length, Nat.mod_lt _ (e l).positive⟩)) :
    Sampler e en where
  n l := k l + l*l
  poly := by
    have p : Polynomial (fun l => l) := ⟨1,1, fun l => by simp⟩
    exact pk.add (p.mul p)
  draw := c
  size := pc
  error l := ((e l).tapes.length : Rat) / ((2^(k l + l*l) : Nat) : Rat)
  small := rounding_small h
  close l := modulo_bound (e l) (en l) (c l)
    (Nat.le_trans (h l) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    (rank l) (bin l) (run l)

end Sampler
end Shark.Nand

