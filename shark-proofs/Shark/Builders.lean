import Shark.Observed

/-! The single-key DPF reductions' cost. With every other coin fixed, the
    reduction finishes the epoch around the challenged key and applies the
    trial's test. Everything before the test is a circuit of one fixed
    polynomial size, chosen before any parameter. -/
namespace Shark.EndToEnd
open Circuits Games
open StashDPF (Lane)
open SecurityTheorem (Role)

variable (x : Parameters)

/-! ### The single-key DPF reduction, data servers -/

/-- The epoch's lookups with one received key supplied from outside. -/
def dataDpfLookup (s : Beaver.Side) (t : Trial x (.data s)) (i : Fin x.m) (l : Lane)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k) (key : l.Key x.tagDPF x.wordDPF) :=
  AppendixB.challengeLookup x.tagDPF x.wordDPF i l (AppendixB.party s) (dataTarget x s t k)
    (fun j _ => u.dpf j) (u.dpf i).1.1 (u.dpf i).2 (fun j _ => (u.dpf i).1.2 j) key

/-- The packed observation the reduction builds from that key. -/
def dataDpfView (s : Beaver.Side) (t : Trial x (.data s)) (i : Fin x.m) (l : Lane)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d) (key : l.Key x.tagDPF x.wordDPF) :
    View x (.data s) :=
  PackedSeedBound.dataExtend x.tagDPF x.wordDPF x.store x.words t.corrupt t.query x.expand x.known s
    extra (dataFinish x s t k u (dataDpfLookup x s t i l k u key))

set_option maxHeartbeats 8000000 in
theorem dpf_data_first_leftTag : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .first)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .first t i .leftTag k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_data_first_leftWord : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .first)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .first t i .leftWord k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_data_first_rightTag : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .first)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .first t i .rightTag k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_data_first_rightWord : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .first)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .first t i .rightWord k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_data_second_leftTag : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .second)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .second t i .leftTag k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_data_second_leftWord : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .second)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .second t i .leftWord k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_data_second_rightTag : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .second)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .second t i .rightTag k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_data_second_rightWord : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .second)) (i : Fin x.m)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x .second t i .rightWord k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

/-- One size for every side and lane. -/
theorem dpf_data_view : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (s : Beaver.Side) (t : Trial x (.data s)) (i : Fin x.m) (l : Lane)
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d),
    PComp base v R (dataDpfView x s t i l k u extra) := by
  obtain ⟨R0, h0⟩ := dpf_data_first_leftTag
  obtain ⟨R1, h1⟩ := dpf_data_first_leftWord
  obtain ⟨R2, h2⟩ := dpf_data_first_rightTag
  obtain ⟨R3, h3⟩ := dpf_data_first_rightWord
  obtain ⟨R4, h4⟩ := dpf_data_second_leftTag
  obtain ⟨R5, h5⟩ := dpf_data_second_leftWord
  obtain ⟨R6, h6⟩ := dpf_data_second_rightTag
  obtain ⟨R7, h7⟩ := dpf_data_second_rightWord
  refine ⟨R0.add (R1.add (R2.add (R3.add (R4.add (R5.add (R6.add R7)))))), fun x base v g s t i l k u extra => ?_⟩
  cases s <;> cases l
  · exact (h0 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h1 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h2 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h3 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h4 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h5 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h6 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h7 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)

/-- What the Gold and transport simulators are shown does not depend on the
    lookup transcript. -/
theorem data_ports_const (s : Beaver.Side) (t : Trial x (.data s))
    (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d)
    (a b : AppendixB.Lookup x.m x.p x.w (StashDPF.WireView x.tagDPF x.wordDPF)) :
    ports x (.data s) (PackedSeedBound.dataExtend x.tagDPF x.wordDPF x.store x.words t.corrupt
        t.query x.expand x.known s extra (dataFinish x s t k u a)) =
    ports x (.data s) (PackedSeedBound.dataExtend x.tagDPF x.wordDPF x.store x.words t.corrupt
        t.query x.expand x.known s extra (dataFinish x s t k u b)) := by
  cases s <;> rfl

/-- The data-server DPF reduction is the trial's test after a circuit whose
    size is a fixed polynomial in the gate cost and the model's dimensions. -/
theorem dpf_wraps_data : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (s : Beaver.Side) (e : Instantiation x (.data s)) (t : Trial x (.data s))
    (cs : List x.Coin) (i : Fin x.m) (l : Lane) (c0 : l.Coin x.tagDPF x.wordDPF)
    (rr : (dpfAdversary x (.data s) e t cs i l c0).Coins),
    Wraps x (.data s) base t (R.eval v) ((dpfAdversary x (.data s) e t cs i l c0).guess rr) := by
  obtain ⟨R, h⟩ := dpf_data_view
  refine ⟨R, fun x base v g s e t cs i l c0 rr => ?_⟩
  obtain ⟨C, hC, hs⟩ := h x base v g s t i l rr.1 rr.2.1.1 rr.2.2.1
  let ref := StashDPF.receiveKey x.tagDPF x.wordDPF l 0 c0
  refine ⟨rr.2.2.2, .pair C (.const (PrimitiveBoundary.decode e.sim
    (ports x (.data s) (dataDpfView x s t i l rr.1 rr.2.1.1 rr.2.2.1 ref)) cs)), ?_, fun key => ?_⟩
  · simpa [Circuit.size] using hs
  · have hp := data_ports_const x s t rr.1 rr.2.1.1 rr.2.2.1
      (dataDpfLookup x s t i l rr.1 rr.2.1.1 key) (dataDpfLookup x s t i l rr.1 rr.2.1.1 ref)
    simp only [testAt, Circuit.eval, hC]
    exact congrArg (fun q => t.test rr.2.2.2 x.known
      (dataDpfView x s t i l rr.1 rr.2.1.1 rr.2.2.1 key) (PrimitiveBoundary.decode e.sim q cs)) hp

/-! ### The single-key DPF reduction, shuffler -/

def dealerDpfLookup (t : Trial x .dealer) (i : Fin x.m) (l : Lane)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k) (key : l.Key x.tagDPF x.wordDPF) :=
  AppendixB.challengeLookup x.tagDPF x.wordDPF i l .dealer (dealerTarget x t k)
    (fun j _ => u.dpf j) (u.dpf i).1.1 (u.dpf i).2 (fun j _ => (u.dpf i).1.2 j) key

def dealerDpfView (t : Trial x .dealer) (i : Fin x.m) (l : Lane)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d) (key : l.Key x.tagDPF x.wordDPF) :
    View x .dealer :=
  PackedSeedBound.dealerExtend (D := x.D) x.tagDPF x.wordDPF x.store x.words t.corrupt t.query
    x.expand x.known extra (dealerFinish x t k u (dealerDpfLookup x t i l k u key))

set_option maxHeartbeats 8000000 in
theorem dpf_dealer_leftTag : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x .dealer) (i : Fin x.m)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d),
    PComp base v R (dealerDpfView x t i .leftTag k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_dealer_leftWord : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x .dealer) (i : Fin x.m)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d),
    PComp base v R (dealerDpfView x t i .leftWord k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_dealer_rightTag : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x .dealer) (i : Fin x.m)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d),
    PComp base v R (dealerDpfView x t i .rightTag k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

set_option maxHeartbeats 8000000 in
theorem dpf_dealer_rightWord : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x .dealer) (i : Fin x.m)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d),
    PComp base v R (dealerDpfView x t i .rightWord k u extra) := by
  apply Exists.intro
  intro x base v g t i k u extra
  use_gates g
  comp

theorem dpf_dealer_view : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x .dealer) (i : Fin x.m) (l : Lane)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d),
    PComp base v R (dealerDpfView x t i l k u extra) := by
  obtain ⟨R0, h0⟩ := dpf_dealer_leftTag
  obtain ⟨R1, h1⟩ := dpf_dealer_leftWord
  obtain ⟨R2, h2⟩ := dpf_dealer_rightTag
  obtain ⟨R3, h3⟩ := dpf_dealer_rightWord
  refine ⟨R0.add (R1.add (R2.add R3)), fun x base v g t i l k u extra => ?_⟩
  cases l
  · exact (h0 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h1 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h2 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)
  · exact (h3 x base v g t i k u extra).le (by simp only [Poly.eval]; omega)

theorem dealer_ports_const (t : Trial x .dealer)
    (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d)
    (a b : AppendixB.Lookup x.m x.p x.w (StashDPF.WireView x.tagDPF x.wordDPF)) :
    ports x .dealer (PackedSeedBound.dealerExtend (D := x.D) x.tagDPF x.wordDPF x.store x.words
        t.corrupt t.query x.expand x.known extra (dealerFinish x t k u a)) =
    ports x .dealer (PackedSeedBound.dealerExtend (D := x.D) x.tagDPF x.wordDPF x.store x.words
        t.corrupt t.query x.expand x.known extra (dealerFinish x t k u b)) := rfl

theorem dpf_wraps_dealer : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (e : Instantiation x .dealer) (t : Trial x .dealer)
    (cs : List x.Coin) (i : Fin x.m) (l : Lane) (c0 : l.Coin x.tagDPF x.wordDPF)
    (rr : (dpfAdversary x .dealer e t cs i l c0).Coins),
    Wraps x .dealer base t (R.eval v) ((dpfAdversary x .dealer e t cs i l c0).guess rr) := by
  obtain ⟨R, h⟩ := dpf_dealer_view
  refine ⟨R, fun x base v g e t cs i l c0 rr => ?_⟩
  obtain ⟨C, hC, hs⟩ := h x base v g t i l rr.1 rr.2.1.1 rr.2.2.1
  let ref := StashDPF.receiveKey x.tagDPF x.wordDPF l 0 c0
  refine ⟨rr.2.2.2, .pair C (.const (PrimitiveBoundary.decode e.sim
    (ports x .dealer (dealerDpfView x t i l rr.1 rr.2.1.1 rr.2.2.1 ref)) cs)), ?_, fun key => ?_⟩
  · simpa [Circuit.size] using hs
  · have hp := dealer_ports_const x t rr.1 rr.2.1.1 rr.2.2.1
      (dealerDpfLookup x t i l rr.1 rr.2.1.1 key) (dealerDpfLookup x t i l rr.1 rr.2.1.1 ref)
    simp only [testAt, Circuit.eval, hC]
    exact congrArg (fun q => t.test rr.2.2.2 x.known
      (dealerDpfView x t i l rr.1 rr.2.1.1 rr.2.2.1 key) (PrimitiveBoundary.decode e.sim q cs)) hp

/-- For either role, every single-key DPF reduction adds a circuit of one
    fixed polynomial size around the trial's test. -/
theorem dpf_overhead : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (r : Role) (e : Instantiation x r) (t : Trial x r)
    (cs : List x.Coin) (i : Fin x.m) (l : Lane) (c0 : l.Coin x.tagDPF x.wordDPF)
    (rr : (dpfAdversary x r e t cs i l c0).Coins),
    Wraps x r base t (R.eval v) ((dpfAdversary x r e t cs i l c0).guess rr) := by
  obtain ⟨R1, h1⟩ := dpf_wraps_data
  obtain ⟨R2, h2⟩ := dpf_wraps_dealer
  refine ⟨R1.add R2, fun x base v g r e t cs i l c0 rr => ?_⟩
  cases r with
  | data s => exact (h1 x base v g s e t cs i l c0 rr).mono (Nat.le_add_right _ _)
  | dealer => exact (h2 x base v g e t cs i l c0 rr).mono (Nat.le_add_left _ _)

end Shark.EndToEnd
