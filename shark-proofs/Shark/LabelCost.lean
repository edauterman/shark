import Shark.Observed

/-! The label-table (PRF) reductions' cost. Each single-key step of the label
    hybrid finishes the epoch on a table that contains the challenge, replays
    the wire simulators, and applies the trial's test. Everything before the
    test is a circuit of one fixed polynomial size. -/
namespace Shark.EndToEnd
open Circuits Games
open SecurityTheorem (Role)

variable (x : Parameters)

/-- The data server's packed view when every DPF key is already simulated,
    as a function of the label tables. -/
def labelDataView (s : Beaver.Side) (t : Trial x (.data s))
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d)
    (tables : TagSetup.DataTape x.n x.m x.G) : View x (.data s) :=
  PackedSeedBound.dataExtend x.tagDPF x.wordDPF x.store x.words t.corrupt t.query x.expand x.known s
    extra (AppendixB.dataEpoch x.tagDPF x.wordDPF s x.store (disclose t.corrupt t.query)
      (TagSetup.dataReal t.query tables) (dataPrep x s u).setup (dataPrep x s u).slots
      (AppendixB.simulatedLookups x.tagDPF x.wordDPF (AppendixB.party s) (dataPrep x s u).dpf))

def labelDealerView (t : Trial x .dealer)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d)
    (tables : TagSetup.DealerTape x.n x.m x.G x.D) : View x .dealer :=
  PackedSeedBound.dealerExtend (D := x.D) x.tagDPF x.wordDPF x.store x.words t.corrupt t.query
    x.expand x.known extra
    (AppendixB.dealerEpoch x.tagDPF x.wordDPF x.store (disclose t.corrupt t.query)
      (TagSetup.dealerReal x.db t.query tables) (dealerPrep x u).slots
      (AppendixB.simulatedLookups x.tagDPF x.wordDPF .dealer (dealerPrep x u).dpf))

set_option maxHeartbeats 16000000 in
theorem label_data_db_first : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .first))
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d) (kp : x.K × x.P) (lay : Layout x.n x.m),
    PComp base v R (fun y : Tags.Table x.n x.m x.G => labelDataView x .first t u extra ((y, Tags.keyedTable x.stash x.pad kp), lay)) := by
  apply Exists.intro
  intro x base v g t u extra kp lay
  use_gates g
  comp

set_option maxHeartbeats 16000000 in
theorem label_data_stash_first : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .first))
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d) (td : Tags.Table x.n x.m x.G) (kpad : x.P) (lay : Layout x.n x.m),
    PComp base v R (fun y : Fin x.n → x.G => labelDataView x .first t u extra ((td, Sum.elim y (x.pad kpad)), lay)) := by
  apply Exists.intro
  intro x base v g t u extra td kpad lay
  use_gates g
  comp

set_option maxHeartbeats 16000000 in
theorem label_data_pad_first : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .first))
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d) (td : Tags.Table x.n x.m x.G) (ts : Fin x.n → x.G) (lay : Layout x.n x.m),
    PComp base v R (fun y : Fin x.m → x.G => labelDataView x .first t u extra ((td, Sum.elim ts y), lay)) := by
  apply Exists.intro
  intro x base v g t u extra td ts lay
  use_gates g
  comp

set_option maxHeartbeats 16000000 in
theorem label_data_db_second : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .second))
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d) (kp : x.K × x.P) (lay : Layout x.n x.m),
    PComp base v R (fun y : Tags.Table x.n x.m x.G => labelDataView x .second t u extra ((y, Tags.keyedTable x.stash x.pad kp), lay)) := by
  apply Exists.intro
  intro x base v g t u extra kp lay
  use_gates g
  comp

set_option maxHeartbeats 16000000 in
theorem label_data_stash_second : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .second))
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d) (td : Tags.Table x.n x.m x.G) (kpad : x.P) (lay : Layout x.n x.m),
    PComp base v R (fun y : Fin x.n → x.G => labelDataView x .second t u extra ((td, Sum.elim y (x.pad kpad)), lay)) := by
  apply Exists.intro
  intro x base v g t u extra td kpad lay
  use_gates g
  comp

set_option maxHeartbeats 16000000 in
theorem label_data_pad_second : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x (.data .second))
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (extra : PackedSecurity.DataExtra x.n x.m x.w x.d) (td : Tags.Table x.n x.m x.G) (ts : Fin x.n → x.G) (lay : Layout x.n x.m),
    PComp base v R (fun y : Fin x.m → x.G => labelDataView x .second t u extra ((td, Sum.elim ts y), lay)) := by
  apply Exists.intro
  intro x base v g t u extra td ts lay
  use_gates g
  comp

set_option maxHeartbeats 16000000 in
theorem label_dealer_stash : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x .dealer)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d) (dl : x.D × Layout x.n x.m) (kpad : x.P),
    PComp base v R (fun y : Fin x.n → x.G => labelDealerView x t u extra (dl, Sum.elim y (x.pad kpad))) := by
  apply Exists.intro
  intro x base v g t u extra dl kpad
  use_gates g
  comp

set_option maxHeartbeats 16000000 in
theorem label_dealer_pad : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (t : Trial x .dealer)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (extra : PackedSecurity.DealerExtra x.n x.m x.w x.d) (dl : x.D × Layout x.n x.m) (ts : Fin x.n → x.G),
    PComp base v R (fun y : Fin x.m → x.G => labelDealerView x t u extra (dl, Sum.elim ts y)) := by
  apply Exists.intro
  intro x base v g t u extra dl ts
  use_gates g
  comp

/-- Every single-key step of the label hybrid adds a circuit of one fixed
    polynomial size around the trial's test. -/
theorem label_overhead : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (r : Role) (e : Instantiation x r) (c : Nat) (_ : Replays x r base e c)
    (t : Trial x r) (sp : LabelSpaces x) (cs : List x.Coin),
    labelSteps x sp (fun _ _ A => ∀ rr, Wraps x r base t (R.eval v + c) (A.test rr)) r
      (labelAdversary x r e t cs) := by
  obtain ⟨R0, h0⟩ := label_data_db_first
  obtain ⟨R1, h1⟩ := label_data_stash_first
  obtain ⟨R2, h2⟩ := label_data_pad_first
  obtain ⟨R3, h3⟩ := label_data_db_second
  obtain ⟨R4, h4⟩ := label_data_stash_second
  obtain ⟨R5, h5⟩ := label_data_pad_second
  obtain ⟨R6, h6⟩ := label_dealer_stash
  obtain ⟨R7, h7⟩ := label_dealer_pad
  refine ⟨R0.add (R1.add (R2.add (R3.add (R4.add (R5.add (R6.add R7)))))),
    fun x base v g r e c rep t sp cs => ?_⟩
  have ho := rep cs
  cases r with
  | data s =>
    cases s
    · exact ⟨fun rr => (Wraps.of_view rr.2.2.2
        (h0 x base v g t rr.2.1 rr.2.2.1 rr.1.1 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega),
        fun rr => (Wraps.of_view rr.2.2.2
        (h1 x base v g t rr.2.1 rr.2.2.1 rr.1.1.1 rr.1.1.2 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega),
        fun rr => (Wraps.of_view rr.2.2.2
        (h2 x base v g t rr.2.1 rr.2.2.1 rr.1.1.1 rr.1.1.2 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega)⟩
    · exact ⟨fun rr => (Wraps.of_view rr.2.2.2
        (h3 x base v g t rr.2.1 rr.2.2.1 rr.1.1 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega),
        fun rr => (Wraps.of_view rr.2.2.2
        (h4 x base v g t rr.2.1 rr.2.2.1 rr.1.1.1 rr.1.1.2 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega),
        fun rr => (Wraps.of_view rr.2.2.2
        (h5 x base v g t rr.2.1 rr.2.2.1 rr.1.1.1 rr.1.1.2 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega)⟩
  | dealer =>
    exact ⟨fun rr => (Wraps.of_view rr.2.2.2
        (h6 x base v g t rr.2.1 rr.2.2.1 rr.1.1 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega),
      fun rr => (Wraps.of_view rr.2.2.2
        (h7 x base v g t rr.2.1 rr.2.2.1 rr.1.1 rr.1.2) ho (fun _ => rfl)).mono (by simp only [Poly.eval]; omega)⟩

end Shark.EndToEnd
