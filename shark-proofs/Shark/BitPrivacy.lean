import Shark.FairCoins
import Shark.PaperPrivacy

/-! Simulation on bit strings. Every distinguisher sees the full encoded
    transcript and can use fresh random bits. The simulator and distinguisher
    each have one nonuniform NAND circuit per security parameter. Bounds cover
    the wire widths, number of random bits and number of gates. -/
namespace Shark.Nand
open Circuits PrimitiveCalls PaperPrivacy
open ConcreteSecurity (bit)
open EpochBound (NegligibleRate)

/-- Slot-major position of the bit for a particular disclosed request. -/
def position (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨j.val + i.val * n, by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

/-- One row of bits per slot, with the requested bit set for a corrupt
    slot and all bits clear for an honest slot. -/
def oneHot (n m : Nat) (z : Leakage n m) : Bits (m*n) := fun b =>
  let i : Fin m := ⟨b.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n m]; exact b.isLt)⟩
  let j : Fin n := ⟨b.val % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
    (Nat.zero_lt_of_lt b.isLt))⟩
  decide (z i = some j)

@[simp] theorem oneHot_at (z : Leakage n m) (i : Fin m) (j : Fin n) :
    oneHot n m z (position i j) = decide (z i = some j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  simp [oneHot, position, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem oneHot_injective (n m : Nat) : Function.Injective (oneHot n m) := by
  intro z z' h
  funext i
  have same (j : Fin n) : z i = some j ↔ z' i = some j := by
    simpa using congrFun h (position i j)
  cases hz : z i with
  | some j => exact ((same j).mp hz).symm
  | none =>
    cases hz' : z' i with
    | none => rfl
    | some j => exact hz.symm.trans ((same j).mpr hz')

/-- One randomized circuit family. The first wires hold the disclosure and
    the remaining wires hold independent unbiased coins. -/
structure Sim (input output : Nat → Nat) where
  n : Nat → Nat
  poly : Polynomial n
  net : ∀ l, Net (input l + n l) (output l)
  size : Polynomial (fun l => (net l).size)

variable {input output : Nat → Nat}

def Sim.law (S : Sim input output) (l : Nat) (x : Bits (input l)) : Law (Bits (output l)) :=
  (Law.uniform (fair (S.n l))).map fun r => (S.net l).run (append x r)

/-- The observer receives a transcript and a fresh independent random tape. -/
def acceptBits (v : Law (Bits n)) (D : Net (n + r) 1) : Rat :=
  v.mean fun x => (Law.uniform (fair r)).mean fun t => bit (D.run (append x t) 0)

/-- The simulator is fixed before both the request sequence and the
    observer. The simulator's only request-dependent input is the encoded
    disclosure. The distinguisher has no restrictions on which bits it reads. -/
def Private {c : Setting} {input output : Nat → Nat}
    (leak : ∀ l, Disclosed c l → Bits (input l))
    (real : ∀ l, Requests c l → Law (Bits (output l))) : Prop :=
  Polynomial input ∧ Polynomial output ∧
    ∃ S : Sim input output, ∀ (q : ∀ l, Requests c l) (coins : Nat → Nat),
      Polynomial coins → ∀ D : ∀ l, Net (output l + coins l) 1,
        Polynomial (fun l => (D l).size) →
          NegligibleRate fun l =>
            (acceptBits (real l (q l)) (D l) -
             acceptBits (S.law l (leak l (disclose (c.corrupt l) (q l)))) (D l)).abs

/-- Replace each random input by a constant pin. -/
def Net.fixCoins (D : Net (n + r) m) (t : Bits r) : Net n m :=
  D.rewire (append Pin.input (fun j => Pin.fixed (t j)))

@[simp] theorem Net.size_fixCoins (D : Net (n + r) m) (t : Bits r) :
    (D.fixCoins t).size = D.size := by simp [fixCoins]

@[simp] theorem Net.run_fixCoins (D : Net (n + r) m) (t : Bits r) (x : Bits n) :
    (D.fixCoins t).run x = D.run (append x t) := by
  rw [fixCoins, run_rewire]
  apply congrArg D.run
  funext i
  cases i using Fin.addCases <;> simp

private theorem fix_gap (a b : Law (Bits n)) (D : Net (n+r) 1) :
    ∃ t : Bits r, (acceptBits a D - acceptBits b D).abs ≤
      (a.mean (fun x => bit ((D.fixCoins t).run x 0)) -
       b.mean (fun x => bit ((D.fixCoins t).run x 0))).abs := by
  unfold acceptBits
  rw [ConcreteSecurity.mean_swap a, ConcreteSecurity.mean_swap b]
  simp only [Net.run_fixCoins]
  exact Uniform.mean_gap (fair r)
    (fun t => a.mean (fun x => bit (D.run (append x t) 0)))
    (fun t => b.mean (fun x => bit (D.run (append x t) 0)))

/-- Nonuniformity permits fixing a different worst tape at each security
    parameter. No uniform procedure for finding that tape is required.
    The simulator is the same one for every test, history and tape. -/
theorem private_of_deterministic {c : Setting} {input output : Nat → Nat}
    {leak : ∀ l, Disclosed c l → Bits (input l)}
    {real : ∀ l, Requests c l → Law (Bits (output l))}
    (pi : Polynomial input) (po : Polynomial output) (S : Sim input output)
    (h : ∀ (q : ∀ l, Requests c l) (D : ∀ l, Net (output l) 1),
      Polynomial (fun l => (D l).size) → NegligibleRate fun l =>
        ((real l (q l)).mean (fun x => bit ((D l).run x 0)) -
         (S.law l (leak l (disclose (c.corrupt l) (q l)))).mean (fun x => bit ((D l).run x 0))).abs) :
    Private (c := c) leak real := by
  refine ⟨pi, po, S, fun q coins _ D size => ?_⟩
  have gap (l : Nat) := fix_gap (real l (q l)) (S.law l (leak l (disclose (c.corrupt l) (q l)))) (D l)
  let t l := Classical.choose (gap l)
  have bound := h q (fun l => (D l).fixCoins (t l)) (by simpa only [Net.size_fixCoins] using size)
  refine EpochBound.negligible_transfer _ _ (fun _ => 0) ?_ bound ?_
  · intro l
    rw [Rat.add_zero]
    exact Classical.choose_spec (gap l)
  · exact fun _ _ => ⟨0, fun _ _ => by simp only [Rat.zero_mul]; decide⟩

end Shark.Nand
