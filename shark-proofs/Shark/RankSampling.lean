import Shark.FairCoins

/-! Sampling an arbitrary finite rank with fair bits. A binary long-division
    circuit processes one input bit at a time, most significant first. A
    comparison with the fixed modulus and one conditional subtraction suffice
    at each step. All arithmetic below is realized with NAND gates. -/

namespace Shark.Nand.Binary
open Circuits

private def cons (b : Bool) (x : Bits n) : Bits (n+1) := wireCons b x
private def tail (x : Bits (n+1)) : Bits n := fun i => x i.succ
private def low (x : Bits (n+1)) : Bits n := fun i => x i.castSucc

@[simp] private theorem head_cons (b : Bool) (x : Bits n) : cons b x 0 = b := by simp [cons]
@[simp] private theorem tail_cons (b : Bool) (x : Bits n) : tail (cons b x) = x := by
  funext i
  simp [cons, tail]

private theorem eta (x : Bits (n+1)) : cons (x 0) (tail x) = x := by
  funext i
  cases i using Fin.cases <;> simp [cons, tail]

private def bit (x : Nat) : Bool := decide (x % 2 = 1)

private theorem bit_nat (x : Nat) : (bit x).toNat = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [bit, h]

/-- Little-endian binary representation. -/
def digits : (n : Nat) → Nat → Bits n
  | 0, _ => Fin.elim0
  | n+1, x => cons (bit x) (digits n (x/2))

/-- Read a little-endian bit string as an unsigned integer. -/
def value : {n : Nat} → Bits n → Nat
  | 0, _ => 0
  | _+1, x => 2 * value (tail x) + (x 0).toNat

@[simp] private theorem value_cons (b : Bool) (x : Bits n) :
    value (cons b x) = 2 * value x + b.toNat := by rw [value, tail_cons, head_cons]

theorem value_lt (x : Bits n) : value x < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := ih (tail x)
    have := Bool.toNat_le (x 0)
    rw [value, Nat.pow_succ]
    omega

theorem value_digits (x n : Nat) (h : x < 2^n) : value (digits n x) = x := by
  induction n generalizing x with
  | zero => change 0 = x; simp at h; exact h.symm
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [digits, value_cons, bit_nat, ih _ (by omega)]
    omega

@[simp] theorem digits_value (x : Bits n) : digits n (value x) = x := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have small := Bool.toNat_le (x 0)
    have rest : (2 * value (tail x) + (x 0).toNat) / 2 = value (tail x) := by omega
    have b : bit (2 * value (tail x) + (x 0).toNat) = x 0 := by
      unfold bit
      cases h : x 0 <;> simp <;> omega
    rw [value, digits, rest, b, ih, eta]

def numbers (n : Nat) : Iso (Bits n) (Fin (2^n)) where
  toFun x := ⟨value x, value_lt x⟩
  invFun i := digits n i.val
  left_inv x := digits_value x
  right_inv i := Fin.ext (value_digits _ _ i.isLt)

private theorem value_low (x : Bits (n+1)) (h : value x < 2^n) : value (low x) = value x := by
  induction n with
  | zero => change 0 = _; simp at h; exact h.symm
  | succ n ih =>
    rw [Nat.pow_succ, value] at h
    have rest : tail (low x) = low (tail x) := by funext i; simp [tail, low]
    have first : low x 0 = x 0 := by simp [low]
    rw [value, rest, first, ih (tail x) (by omega)]
    rfl

/-! ### Single-bit circuits and wiring -/

private def join (b : Net i 1) (a : Net i n) : Net i (n+1) :=
  (a.parallel b).comp (.output
    (wireCons (.input (Fin.natAdd n (0 : Fin 1))) (fun j => .input (j.castAdd 1))))

@[simp] private theorem join_run (b : Net i 1) (a : Net i n) (x : Bits i) :
    (join b a).run x = cons (b.run x 0) (a.run x) := by
  funext j
  cases j using Fin.cases <;> simp [join, cons]

@[simp] private theorem join_size (b : Net i 1) (a : Net i n) :
    (join b a).size = a.size + b.size := by simp [join]

private def wire (i : Fin n) : Net n 1 := .output fun _ => .input i

private def gate (a b : Net n 1) : Net n 1 :=
  (a.parallel b).comp (.nand (.input 0) (.input 1) (.output (fun _ => .input 0)))

@[simp] private theorem gate_run (a b : Net n 1) (x : Bits n) :
    (gate a b).run x 0 = !(a.run x 0 && b.run x 0) := by
  have ea : (0 : Fin 2) = (0 : Fin 1).castAdd 1 := rfl
  have eb : (1 : Fin 2) = (0 : Fin 1).natAdd 1 := rfl
  simp only [gate, Net.run_comp, Net.run_parallel, Net.run, Pin.run, ea, eb, push,
    wireCons_zero, append_castAdd, append_natAdd]

@[simp] private theorem gate_size (a b : Net n 1) :
    (gate a b).size = a.size + b.size + 1 := by simp [gate]

private def invG (a : Net n 1) := gate a a
private def orG (a b : Net n 1) := gate (invG a) (invG b)
private def andG (a b : Net n 1) := invG (gate a b)
private def xorG (a b : Net n 1) := gate (gate (invG a) b) (gate a (invG b))
private def muxG (c a b : Net n 1) := gate (gate c a) (gate (invG c) b)

@[simp] private theorem muxG_run (c a b : Net n 1) (x : Bits n) :
    (muxG c a b).run x 0 = bif c.run x 0 then a.run x 0 else b.run x 0 := by
  simp only [muxG, gate_run, invG]
  cases c.run x 0 <;> simp

private def select (c : Fin i) : {n : Nat} → (Fin n → Fin i) → (Fin n → Fin i) → Net i n
  | 0, _, _ => .output Fin.elim0
  | n+1, a, b => join (muxG (wire c) (wire (a 0)) (wire (b 0)))
      (select c (n := n) (fun j => a j.succ) (fun j => b j.succ))

@[simp] private theorem select_run (c : Fin i) (a b : Fin n → Fin i) (x : Bits i) :
    (select c a b).run x = bif x c then (fun j => x (a j)) else (fun j => x (b j)) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    rw [select, join_run, ih, muxG_run]
    funext j
    cases h : x c <;> cases j using Fin.cases <;> simp [wire, cons, h]

@[simp] private theorem select_size (c : Fin i) (a b : Fin n → Fin i) :
    (select c a b).size = n * 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [select, ih, muxG, wire, invG, Nat.succ_mul]

/-! ### Subtract a public constant, returning the borrow bit first -/

private def carry (k : Bool) : Net (n+2) 1 :=
  if k then orG (invG (wire 1)) (wire 0) else andG (invG (wire 1)) (wire 0)

private def diff (k : Bool) : Net (n+2) 1 :=
  let d := xorG (wire 0) (wire 1)
  if k then invG d else d

private theorem column (k : Bool) (x : Bits (n+2)) :
    ((diff k).run x 0).toNat + k.toNat + (x 0).toNat =
    (x 1).toNat + 2 * ((carry k).run x 0).toNat := by
  cases k <;> simp [diff, carry, orG, andG, invG, xorG, wire]
  all_goals cases x 0 <;> cases x 1 <;> decide

private def swap (n : Nat) : Net (n+2) (n+2) :=
  .output (wireCons (.input 1) (wireCons (.input 0) (fun j => .input j.succ.succ)))

@[simp] private theorem swap_run (b : Bool) (x : Bits (n+1)) :
    (swap n).run (cons b x) = cons (x 0) (cons b (tail x)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp only [swap, Net.run, Pin.run, cons, wireCons_succ, tail]

private def sub : (n : Nat) → Nat → Net (n+1) (n+1)
  | 0, _ => .output .input
  | n+1, k =>
    let rest := join (carry (bit k)) (.output fun i : Fin n => .input i.succ.succ)
    let upper := rest.comp (sub n (k/2))
    (join (diff (bit k)) upper).comp (swap n)

private theorem sub_correct (x : Bits (n+1)) (k : Nat) (h : k < 2^n) :
    let y := (sub n k).run x
    value (tail y) + k + (x 0).toNat = value (tail x) + 2^n * (y 0).toNat := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using h
    simp [sub, value, this]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    let r := cons ((carry (bit k)).run x 0) (tail (tail x))
    let u := (sub n (k/2)).run r
    have hi := ih r (k/2) (by omega)
    change value (tail u) + k/2 + (r 0).toNat =
      value (tail r) + 2^n * (u 0).toNat at hi
    simp only [r, tail_cons, head_cons] at hi
    have lo := column (bit k) x
    rw [bit_nat] at lo
    have y : (sub (n+1) k).run x =
        cons (u 0) (cons ((diff (bit k)).run x 0) (tail u)) := by
      rw [sub, Net.run_comp, join_run, swap_run, Net.run_comp, join_run]
      rfl
    simp only [y, head_cons, tail_cons, value_cons, Nat.pow_succ]
    have first : tail x 0 = x 1 := rfl
    have eq : value (tail x) = 2 * value (tail (tail x)) + (x 1).toNat := by
      rw [value, first]
    rw [eq, Nat.mul_comm (2^n), Nat.mul_assoc 2 (2^n)]
    omega

private theorem sub_size (n k : Nat) : (sub n k).size ≤ n * 20 := by
  induction n generalizing k with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (k/2)
    simp only [sub, Net.size_comp, join_size, Net.size, swap, Nat.succ_mul]
    cases h : bit k <;> simp [diff, carry, orG, andG, invG, xorG, wire] <;> omega

/-- For an input less than twice the modulus, subtract once if needed.
    The input has one extra bit. A borrow selects the original word. -/
private def reduce (N w : Nat) : Net (w+1) w :=
  let minus := (sub (w+1) N).rewire (wireCons (.fixed false) .input)
  let both := (Net.output Pin.input).parallel minus
  both.comp (select (.natAdd (w+1) 0)
    (fun i => i.castSucc.castAdd (w+2)) (fun i => i.castSucc.succ.natAdd (w+1)))

private theorem reduce_size (N w : Nat) : (reduce N w).size ≤ (w+1) * 24 := by
  have := sub_size (w+1) N
  simp [reduce]
  omega

private theorem reduce_run (x : Bits (w+1)) (N : Nat) :
    (reduce N w).run x = let out := (sub (w+1) N).run (cons false x)
      bif out 0 then low x else low (tail out) := by
  have eq : (fun i => (wireCons (.fixed false) Pin.input i : Pin (w+1)).run x) = cons false x := by
    funext i
    cases i using Fin.cases <;> simp [cons]
  simp only [reduce, Net.run_comp, select_run, Net.run_parallel, Net.run_rewire, eq]
  simp only [Net.run, Pin.run, append_castAdd, append_natAdd]
  rfl

private theorem reduce_correct {N : Nat} (x : Bits (w+1)) (hw : N ≤ 2^w)
    (small : value x < 2*N) : value ((reduce N w).run x) = value x % N := by
  have pos : 0 < 2^w := Nat.pow_pos (by decide)
  have fit : N < 2^(w+1) := by rw [Nat.pow_succ]; omega
  let y := (sub (w+1) N).run (cons false x)
  have eq := sub_correct (cons false x) N fit
  have hx : value x < 2^(w+1) := value_lt x
  have hy : value (tail y) < 2^(w+1) := value_lt _
  simp only [head_cons, tail_cons, Bool.toNat_false, Nat.add_zero] at eq
  change value (tail y) + N = value x + 2^(w+1) * (y 0).toNat at eq
  rw [reduce_run]
  change value (bif y 0 then low x else low (tail y)) = _
  cases b : y 0 with
  | true =>
    simp only [b, Bool.toNat_true, Nat.mul_one] at eq
    have lt : value x < N := by omega
    exact (value_low x (Nat.lt_of_lt_of_le lt hw)).trans (Nat.mod_eq_of_lt lt).symm
  | false =>
    simp only [b, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at eq
    change value (low (tail y)) = _
    rw [value_low _ (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### Long division and rank sampling -/

/-- Reduce an unsigned `n`-bit input modulo a public positive constant
    `N ≤ 2^w`. Each extra input bit adds one subtraction and one selection. -/
def modulo (N w : Nat) : (n : Nat) → Net n w
  | 0 => .output fun _ => .fixed false
  | n+1 =>
    let rest := (modulo N w n).rewire fun j => .input j.succ
    (join (wire 0) rest).comp (reduce N w)

theorem modulo_size (N w n : Nat) : (modulo N w n).size ≤ n * ((w+1)*24) := by
  induction n with
  | zero => simp [modulo]
  | succ n ih =>
    simp only [modulo, Net.size_comp, join_size, wire, Net.size, Net.size_rewire, Nat.add_zero,
      Nat.succ_mul n]
    exact Nat.add_le_add ih (reduce_size N w)

private theorem zero_value (w : Nat) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [value]
    change 2 * value (fun _ : Fin w => false) + 0 = 0
    rw [ih, Nat.mul_zero]

theorem modulo_value {N w n : Nat} (positive : 0 < N) (hw : N ≤ 2^w) (x : Bits n) :
    value ((modulo N w n).run x) = value x % N := by
  induction n with
  | zero => simp [modulo, zero_value, value]
  | succ n ih =>
    have rest := ih (tail x)
    simp only [modulo, Net.run_comp, join_run, wire, Net.run, Pin.run, Net.run_rewire]
    rw [reduce_correct _ hw]
    · change value (cons (x 0) ((modulo N w n).run (tail x))) % N = _
      rw [value_cons, rest, ← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod]
      rfl
    · change value (cons (x 0) ((modulo N w n).run (tail x))) < _
      rw [value_cons, rest]
      have := Nat.mod_lt (value (tail x)) positive
      have := Bool.toNat_le (x 0)
      omega

theorem modulo_run {N w n : Nat} (positive : 0 < N) (hw : N ≤ 2^w) (x : Bits n) :
    (modulo N w n).run x = digits w (value x % N) := by
  rw [← modulo_value positive hw, digits_value]

private def enumFin (N : Nat) (positive : 0 < N) : NonemptyEnumeration (Fin N) :=
  ⟨List.finRange N, List.nodup_finRange N, List.mem_finRange, by simpa using positive⟩

private def finRank (N : Nat) (positive : 0 < N) :
    Iso (Fin N) (Fin (enumFin N positive).tapes.length) where
  toFun i := i.cast List.length_finRange.symm
  invFun i := i.cast List.length_finRange
  left_inv _ := rfl
  right_inv _ := rfl

/-- Draw an element of `Fin (N l)` in little-endian binary. This circuit
    uses `w l + l²` fair bits and at most `24 * (w l + 1) * (w l + l²)`
    NAND gates. It handles non-power-of-two moduli and singleton types. -/
def sampleFin {N w : Nat → Nat} (e : ∀ l, NonemptyEnumeration (Fin (N l)))
    (pw : Polynomial w) (hw : ∀ l, N l ≤ 2^(w l)) :
    Sampler e (fun l i => digits (w l) i.val) := by
  have pos (l : Nat) : 0 < N l := Nat.zero_lt_of_lt
    ((e l).tapes.get ⟨0, (e l).positive⟩).isLt
  have p : Polynomial (fun l => l) := ⟨1,1, fun l => by simp⟩
  have pc : Polynomial (fun l => (modulo (N l) (w l) (w l + l*l)).size) := by
    obtain ⟨a,z,h⟩ := (pw.add (p.mul p)).mul ((pw.add (Polynomial.const 1)).mul (Polynomial.const 24))
    exact ⟨a, z, fun l => Nat.le_trans (modulo_size ..) (h l)⟩
  have h (l : Nat) : (enumFin (N l) (pos l)).tapes.length ≤ 2^(w l) := by
    simpa only [enumFin, List.length_finRange] using hw l
  let s := Sampler.ofRank (fun l => enumFin (N l) (pos l))
    (fun l i => digits (w l) i.val) w pw h (fun l => finRank (N l) (pos l))
    (fun l => numbers _) (fun l => modulo (N l) (w l) (w l + l*l)) pc
    (fun l x => by
      simp only [finRank, Fin.val_cast, enumFin, List.length_finRange, numbers]
      exact modulo_run (pos l) (hw l) x)
  exact s.transport e (fun _ => Iso.refl _)

/-- Every listing of the tape space gives a ranking. This is a mathematical
    bijection only. Generating the rank bits does not require indexing the list. -/
noncomputable def rank (e : NonemptyEnumeration X) : Iso X (Fin e.tapes.length) where
  toFun x := Classical.choose (List.get_of_mem (e.complete x))
  invFun i := e.tapes.get i
  left_inv x := Classical.choose_spec (List.get_of_mem (e.complete x))
  right_inv i := Fin.ext (e.nodup.getElem_inj.mp (Classical.choose_spec (List.get_of_mem (e.complete (e.tapes.get i)))))

/-- An injective width-`w` code suffices for the bound `|X| ≤ 2^w`. -/
theorem length_le (e : NonemptyEnumeration X) (enc : X → Bits w)
    (inj : Function.Injective enc) : e.tapes.length ≤ 2^w := by
  have nd : (e.tapes.map enc).Nodup := e.nodup.map enc (fun _ _ h eq => h (inj eq))
  have sub : e.tapes.map enc ⊆ (fair w).tapes := fun x _ => (fair w).complete x
  simpa only [List.length_map, fair_length] using nd.length_le_of_subset sub

/-- A sampler for a structured tape whose circuit input is its binary rank.
    The circuit consuming this tape must handle the stated ranking. -/
def sampleRank {R : Nat → Type} (e : ∀ l, NonemptyEnumeration (R l)) {w : Nat → Nat}
    (pw : Polynomial w) (hw : ∀ l, (e l).tapes.length ≤ 2 ^ w l)
    (order : ∀ l, Iso (R l) (Fin (e l).tapes.length)) :
    Sampler e (fun l x => digits (w l) ((order l).toFun x).val) :=
  (sampleFin (fun l => enumFin _ (e l).positive) pw hw).transport e order

/-- If the circuit uses a different tape format, compose with an explicit
    binary-rank decoder. Its behavior on unused codewords is unrestricted. -/
def sampleEncoded {R : Nat → Type} (e : ∀ l, NonemptyEnumeration (R l)) {w : Nat → Nat}
    (pw : Polynomial w) (enc : ∀ l, R l → Bits (w l)) (inj : ∀ l, Function.Injective (enc l))
    (order : ∀ l, Iso (R l) (Fin (e l).tapes.length))
    (decoder : ∀ l, Net (w l) (w l)) (cost : Polynomial fun l => (decoder l).size)
    (correct : ∀ l x, (decoder l).run (digits (w l) ((order l).toFun x).val) = enc l x) :
    Sampler e enc := by
  let s := sampleRank e pw (fun l => length_le (e l) (enc l) (inj l)) order
  have eq : (fun l x => (decoder l).run (digits (w l) ((order l).toFun x).val)) = enc :=
    funext fun l => funext (correct l)
  exact eq ▸ s.post decoder cost

end Shark.Nand.Binary
