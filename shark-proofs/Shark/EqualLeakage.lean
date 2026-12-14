import Shark.CircuitSecurity

/-! Two fixed histories with the same corrupt-client disclosures give the
    same ideal distribution for the same trial observer. Their real games
    are therefore indistinguishable whenever both meet the epoch hypotheses. -/
namespace Shark.EndToEnd
open Circuits (Basis)
open SecurityTheorem (Role)
open EpochBound (NegligibleRate)

/-- Only the request sequence changes. The observer, its coins and the
    collision handler are the very same functions in the two games. -/
theorem idealProbability_same_disclosure (x : Parameters) (r : Role) (e : Instantiation x r)
    (t : Trial x r) (q : Trace x.n x.m) (sampler : TapeSimulator x r)
    (same : disclose t.corrupt t.query = disclose t.corrupt q) :
    idealProbability x r e t sampler =
      idealProbability x r e {t with query := q} sampler := by
  simp only [idealProbability,same]

private theorem badRunSize_with_query (x : Parameters) (r : Role) (base : Basis)
    (e : Instantiation x r) (t : Trial x r) (q : Trace x.n x.m)
    (h : BadRunSize x r base e t b) : BadRunSize x r base e {t with query := q} b := by
  intro k u bad
  have prior := h k u bad
  cases r with
  | data s =>
    change BlockStore.dataBad x.db x.stash x.pad k = true at bad
    simpa only [rawCore,PackedSeedBound.dataRaw,PackedSecurity.dataRun,bad,↓reduceIte]
      using prior
  | dealer =>
    change BlockStore.dealerBad x.db x.stash x.pad k = true at bad
    simpa only [rawCore,PackedSeedBound.dealerRaw,PackedSecurity.dealerRun,bad,↓reduceIte]
      using prior

/-- The collision handler may be chosen separately for the second history;
    it can affect the real view. The ideal game never consults this handler. -/
theorem EpochPrivacy.same_disclosure_with_failure {cfg : Nat → Parameters} {r : Role}
    {inst : ∀ l, Instantiation (cfg l) r} {base : Nat → Basis}
    (epoch : EpochPrivacy cfg r inst base) (t : ∀ l, Trial (cfg l) r)
    (q : ∀ l, Trace (cfg l).n (cfg l).m)
    (failure : ∀ l, Key (cfg l) r → Raw (cfg l) r →
      ConcreteSecurity.Failure (cfg l).m (cfg l).k (cfg l).p (Width (cfg l)) (View (cfg l) r))
    (efficient : Efficient cfg r base t) (cost : BadRunCost cfg r base inst t)
    (cost' : BadRunCost cfg r base inst (fun l => {t l with query := q l, failure := failure l}))
    (wf : ∀ l, WellFormed (cfg l) r (inst l) (t l))
    (wf' : ∀ l, WellFormed (cfg l) r (inst l) {t l with query := q l, failure := failure l})
    (same : ∀ l, disclose (t l).corrupt (t l).query = disclose (t l).corrupt (q l)) :
    NegligibleRate (fun l => (realProbability (cfg l) r (inst l) (t l) -
      realProbability (cfg l) r (inst l) {t l with query := q l, failure := failure l}).abs) := by
  let t' := fun l => {t l with query := q l, failure := failure l}
  have efficient' : Efficient cfg r base t' := efficient
  have h := epoch t efficient cost wf
  have h' := epoch t' efficient' cost' wf'
  apply EpochBound.negligible_transfer _ _ _ _ h h'
  intro l
  let real := realProbability (cfg l) r (inst l)
  let ideal := fun trial => idealProbability (cfg l) r (inst l) trial (simulate (cfg l) r (inst l).sim)
  change (real (t l)-real (t' l)).abs ≤ (real (t l)-ideal (t l)).abs + (real (t' l)-ideal (t' l)).abs
  have eq : ideal (t l) = ideal (t' l) := idealProbability_same_disclosure _ _ _ _ _ _ (same l)
  rw [← eq]
  generalize real (t l) = a, real (t' l) = b, ideal (t l) = c
  unfold Rat.abs
  split <;> split <;> split <;> grind only

/-- Both trials retain the same efficient observer and collision handler.
    Gold-frame validity and primitive callback coverage may depend on the
    requests, so the statement checks well-formedness on each sequence. -/
theorem EpochPrivacy.same_disclosure {cfg : Nat → Parameters} {r : Role}
    {inst : ∀ l, Instantiation (cfg l) r} {base : Nat → Basis}
    (epoch : EpochPrivacy cfg r inst base) (t : ∀ l, Trial (cfg l) r)
    (q : ∀ l, Trace (cfg l).n (cfg l).m)
    (efficient : Efficient cfg r base t) (failureCost : BadRunCost cfg r base inst t)
    (wf : ∀ l, WellFormed (cfg l) r (inst l) (t l))
    (wf' : ∀ l, WellFormed (cfg l) r (inst l) {t l with query := q l})
    (same : ∀ l, disclose (t l).corrupt (t l).query = disclose (t l).corrupt (q l)) :
    NegligibleRate (fun l => (realProbability (cfg l) r (inst l) (t l) -
      realProbability (cfg l) r (inst l) {t l with query := q l}).abs) := by
  let t' := fun l => {t l with query := q l}
  obtain ⟨b,hpoly,hsize⟩ := failureCost
  have cost' : BadRunCost cfg r base inst t' :=
    ⟨b,hpoly,fun l => badRunSize_with_query _ _ _ _ _ _ (hsize l)⟩
  exact epoch.same_disclosure_with_failure t q (fun l => (t l).failure) efficient
    ⟨b,hpoly,hsize⟩ cost' wf wf' same

end Shark.EndToEnd
