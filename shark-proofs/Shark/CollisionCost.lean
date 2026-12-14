import Shark.Gates

/-! The collision test's cost: each single-key step of its label hybrid is a
    circuit of one fixed polynomial size. -/
namespace Shark.EndToEnd
open Circuits Games

set_option maxHeartbeats 2000000 in
theorem collision_dbStep : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (sp : LabelSpaces x)
    (rr : (PRFHybrid.dbStep x.stash x.pad sp.kKeys sp.pKeys sp.layouts (collisionAdversary x)).Coins),
    PComp base v R ((PRFHybrid.dbStep x.stash x.pad sp.kKeys sp.pKeys sp.layouts (collisionAdversary x)).test rr) := by
  apply Exists.intro
  intro x base v g sp rr
  use_gates g
  comp

set_option maxHeartbeats 2000000 in
theorem collision_stashStep : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (sp : LabelSpaces x)
    (rr : (PRFHybrid.stashStep x.pad sp.pKeys sp.dTables sp.layouts (collisionAdversary x)).Coins),
    PComp base v R ((PRFHybrid.stashStep x.pad sp.pKeys sp.dTables sp.layouts (collisionAdversary x)).test rr) := by
  apply Exists.intro
  intro x base v g sp rr
  use_gates g
  comp

set_option maxHeartbeats 2000000 in
theorem collision_padStep : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (sp : LabelSpaces x)
    (rr : (PRFHybrid.padStep sp.dTables sp.sTables sp.layouts (collisionAdversary x)).Coins),
    PComp base v R ((PRFHybrid.padStep sp.dTables sp.sTables sp.layouts (collisionAdversary x)).test rr) := by
  apply Exists.intro
  intro x base v g sp rr
  use_gates g
  comp

set_option maxHeartbeats 2000000 in
theorem collision_collisionDbStep : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (sp : LabelSpaces x)
    (rr : (PRFHybrid.collisionDbStep x.stash x.pad sp.kKeys sp.pKeys sp.layouts (collisionAdversary x)).Coins),
    PComp base v R ((PRFHybrid.collisionDbStep x.stash x.pad sp.kKeys sp.pKeys sp.layouts (collisionAdversary x)).test rr) := by
  apply Exists.intro
  intro x base v g sp rr
  use_gates g
  comp

set_option maxHeartbeats 2000000 in
theorem collision_collisionStashStep : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (sp : LabelSpaces x)
    (rr : (PRFHybrid.collisionStashStep x.pad sp.pKeys sp.dTables sp.layouts (collisionAdversary x)).Coins),
    PComp base v R ((PRFHybrid.collisionStashStep x.pad sp.pKeys sp.dTables sp.layouts (collisionAdversary x)).test rr) := by
  apply Exists.intro
  intro x base v g sp rr
  use_gates g
  comp

set_option maxHeartbeats 2000000 in
theorem collision_collisionPadStep : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (sp : LabelSpaces x)
    (rr : (PRFHybrid.collisionPadStep sp.dTables sp.sTables sp.layouts (collisionAdversary x)).Coins),
    PComp base v R ((PRFHybrid.collisionPadStep sp.dTables sp.sTables sp.layouts (collisionAdversary x)).test rr) := by
  apply Exists.intro
  intro x base v g sp rr
  use_gates g
  comp

/-- The collision test's label hybrid consists of circuits of one polynomial size. -/
theorem collision_cost : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (sp : LabelSpaces x) (r : SecurityTheorem.Role),
    collisionSteps x sp (fun _ _ A => Small base (R.eval v) A) r (collisionAdversary x) := by
  obtain ⟨R0, h0⟩ := collision_dbStep
  obtain ⟨R1, h1⟩ := collision_stashStep
  obtain ⟨R2, h2⟩ := collision_padStep
  obtain ⟨R3, h3⟩ := collision_collisionDbStep
  obtain ⟨R4, h4⟩ := collision_collisionStashStep
  obtain ⟨R5, h5⟩ := collision_collisionPadStep
  refine ⟨R0.add (R1.add (R2.add (R3.add (R4.add R5)))), fun x base v g sp r => ?_⟩
  cases r
  · exact ⟨fun rr => (h0 x base v g sp rr).le (by simp only [Poly.eval]; omega),
      fun rr => (h1 x base v g sp rr).le (by simp only [Poly.eval]; omega),
      fun rr => (h2 x base v g sp rr).le (by simp only [Poly.eval]; omega)⟩
  · exact ⟨fun rr => (h3 x base v g sp rr).le (by simp only [Poly.eval]; omega),
      fun rr => (h4 x base v g sp rr).le (by simp only [Poly.eval]; omega),
      fun rr => (h5 x base v g sp rr).le (by simp only [Poly.eval]; omega)⟩

end Shark.EndToEnd
