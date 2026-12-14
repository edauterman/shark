import Shark.BitGames
import Shark.BooleanGates
import Shark.BitPrivacy
import Shark.RankSampling
import Shark.BlockStorePrivacy

/-! Simulation with ordinary bit inputs, outputs and randomness. A circuit
    on structured coins is compiled once, with all disclosure and tape bits
    live. Prepending a fair-bit sampler changes the acceptance probability
    by at most its statistical error. The final observer is unrestricted
    apart from its NAND size and polynomial number of random bits. -/
namespace Shark.Nand
open Circuits PaperPrivacy PrimitiveCalls
open Protocol (programs)
open ConcreteSecurity (bit)

theorem polynomial_le {s t : Nat → Nat} (ht : Polynomial t) (le : ∀ l, s l ≤ t l) :
    Polynomial s := by
  obtain ⟨a,z,h⟩ := ht
  exact ⟨a,z,fun l => Nat.le_trans (le l) (h l)⟩

/-- A transcript may contain lists of unbounded length as a Lean type.
    A bounded encoding has to recover every real sample, over *all* request
    sequences, including executions with collisions. None of the inputs
    to the decoder other than the string may depend on the history. All
    layout projections must also be directly accessible on that support. -/
structure ViewCode {c : Setting} {V : Nat → Type} [∀ l, Shape (V l)] (L : Nat → BitLayout)
    (real : ∀ l, Requests c l → Law (V l)) where
  width : Nat → Nat
  poly : Polynomial width
  encode : ∀ l, V l → Bits (width l)
  read : ∀ l i, (L l).reads (fun x => encode l x i)
  complete : ∀ l (p : V l → Bool), (L l).reads p → ∃ pin : Pin (width l),
    ∀ q v, v ∈ (real l q).samples → pin.run (encode l v) = p v
  decode : ∀ l, Bits (width l) → Option (V l)
  faithful : ∀ l q v, v ∈ (real l q).samples → decode l (encode l v) = some v

variable {c : Setting} {V R : Nat → Type} {L : Nat → BitLayout}
    [∀ l, Shape (V l)] [∀ l, Shape (R l)]
    {real : ∀ l, Requests c l → Law (V l)}
    {coins : ∀ l, NonemptyEnumeration (R l)}

def ViewCode.law (out : ViewCode (c := c) L real) (l : Nat) (q : Requests c l) :
    Law (Bits (out.width l)) := (real l q).map (out.encode l)

/-- In particular a constant redaction cannot stand in for a transcript
    containing two distinct possible values. -/
theorem ViewCode.injective (out : ViewCode (c := c) L real) (l : Nat)
    {q q' : Requests c l} {x y} (hx : x ∈ (real l q).samples) (hy : y ∈ (real l q').samples)
    (h : out.encode l x = out.encode l y) : x = y :=
  Option.some.inj ((out.faithful l q x hx).symm.trans
    ((congrArg (out.decode l) h).trans (out.faithful l q' y hy)))

/-- The independent random source for the simulator. It has no access
    to the disclosure, the real view or the observer. -/
structure RandomSource (L : Nat → BitLayout) {R : Nat → Type} [∀ l, Shape (R l)]
    (coins : ∀ l, NonemptyEnumeration (R l)) where
  code : InputCode L R
  order : ∀ l, Iso (R l) (Fin (coins l).tapes.length)
  unrank : ∀ l, Net (code.width l) (code.width l)
  cost : Polynomial fun l => (unrank l).size
  correct : ∀ l x, (unrank l).run (Binary.digits (code.width l) ((order l).toFun x).val) =
    code.encode l x

/-- The source needs only a deterministic decoder for a finite rank.
    Long division on fair bits and its negligible bias are proved separately. -/
def RandomSource.sample (src : RandomSource L coins) : Sampler coins src.code.encode :=
  Binary.sampleEncoded coins src.code.poly src.code.encode src.code.inj
    src.order src.unrank src.cost src.correct

abbrev disclosureWidth (c : Setting) (l : Nat) := c.slots l * c.blocks l
abbrev leakBits (c : Setting) (l : Nat) : Disclosed c l → Bits (disclosureWidth c l) :=
  oneHot (c.blocks l) (c.slots l)

/-- A sufficient local representation rule for the one-hot disclosure. -/
theorem disclosure_pins (L : BitLayout) (n m : Nat)
    (repr : ∀ p : Option (Fin n) → Bool, L.reads p → ∃ j, p = fun x => decide (x = some j)) :
    L.Holds (oneHot n m) id := by
  intro p hp
  obtain ⟨i,q,hq,rfl⟩ := (L.array p).mp hp
  obtain ⟨j,rfl⟩ := repr q hq
  exact ⟨.input (position i j), fun x => oneHot_at x i j⟩

/-- Use the first wires for the disclosure and the rest for independent
    sampler coins. The gate counts of the two networks add. -/
def withSampler (draw : Net n k) (core : Net (i+k) o) : Net (i+n) o :=
  ((Net.output (fun j : Fin i => Pin.input (j.castAdd n))).parallel
    (draw.rewire (fun j => .input (j.natAdd i)))).comp core

@[simp] theorem withSampler_size (draw : Net n k) (core : Net (i+k) o) :
    (withSampler draw core).size = draw.size + core.size := by simp [withSampler]

@[simp] theorem withSampler_run (draw : Net n k) (core : Net (i+k) o)
    (x : Bits i) (r : Bits n) :
    (withSampler draw core).run (append x r) = core.run (append x (draw.run r)) := by
  simp [withSampler]

private theorem compile_sim (out : ViewCode (c := c) L real) (src : RandomSource L coins)
    (pins : ∀ l, (L l).Holds (leakBits c l) id)
    (S : ∀ l, Disclosed c l × R l → V l)
    (eff : ∃ s, Polynomial s ∧ ∀ l, Computable (L l).basis (s l) (S l)) :
    ∃ sim : Sim (disclosureWidth c) out.width, ∀ l (z : Disclosed c l)
      (test : Bits (out.width l) → Bool),
      (((Law.uniform (coins l)).mean fun r => bit (test (out.encode l (S l (z,r))))) -
       (sim.law l (leakBits c l z)).mean (fun x => bit (test x))).abs ≤ src.sample.error l := by
  obtain ⟨s,ps,small⟩ := eff
  let input l (x : Disclosed c l × R l) := append (leakBits c l x.1) (src.code.encode l x.2)
  have wired (l : Nat) : (L l).Holds (input l) id := by
    have left : (L l).Holds (fun x : Disclosed c l × R l => leakBits c l x.1) Prod.fst := by
      intro p hp
      obtain ⟨i,h⟩ := pins l p hp
      exact ⟨i,fun x => h x.1⟩
    have right : (L l).Holds (fun x : Disclosed c l × R l => src.code.encode l x.2) Prod.snd := by
      intro p hp
      obtain ⟨i,h⟩ := src.code.pins l p hp
      exact ⟨i,fun x => h x.2⟩
    exact (L l).hold_pair ((L l).hold_left left _) ((L l).hold_right right _)
  have lowered l := (L l).compile (small l) (wired l) (out.encode l) (out.read l)
  let core l := Classical.choose (lowered l)
  have cost : Polynomial (fun l => (core l).size) :=
    polynomial_le ps (fun l => (Classical.choose_spec (lowered l)).1)
  let sim : Sim (disclosureWidth c) out.width :=
    ⟨src.sample.n,src.sample.poly,fun l => withSampler (src.sample.draw l) (core l),
      by simpa only [withSampler_size] using src.sample.size.add cost⟩
  refine ⟨sim,fun l z test => ?_⟩
  have run (r : R l) :
      (core l).run (append (leakBits c l z) (src.code.encode l r)) = out.encode l (S l (z,r)) :=
    (Classical.choose_spec (lowered l)).2 (z,r)
  have near := src.sample.close l (fun b => test ((core l).run (append (leakBits c l z) b)))
  rw [← mean_bit, ← mean_bit] at near
  simp only [run] at near
  simp only [sim, Sim.law, PrimitiveBoundary.mean_map, withSampler_run]
  rw [show ∀ a b : Rat, (a-b).abs = (b-a).abs by
    intro a b; unfold Rat.abs; split <;> split <;> grind only]
  exact near

/-- Full transfer. A fixed circuit for each disclosure length handles
    *all* disclosures. Every NAND test on its outputs is in scope. -/
theorem private_of_typed (out : ViewCode (c := c) L real) (src : RandomSource L coins)
    (width : Polynomial (disclosureWidth c))
    (pins : ∀ l, (L l).Holds (leakBits c l) id)
    (h : Secure c (programs c V (fun l => (L l).basis) R coins) real) :
    Private (c := c) (leakBits c) out.law := by
  let v : Nat → Nat → Nat := fun _ _ => 3
  have bools (l : Nat) : BoolOps (L l).basis (v l) := (L l).boolOps (Nat.le_refl 3)
  have p : Polynomial (fun l => v l 0) := Polynomial.const 3
  obtain ⟨S, ps, secure⟩ := h
  obtain ⟨sim, approx⟩ := compile_sim out src pins S ps
  refine private_of_deterministic width out.poly sim ?_
  intro q D pd
  let test l (x : V l) := (D l).run (out.encode l x) 0
  have typed (l : Nat) :
      Computable (L l).basis (1 + (D l).size * (v l 0 + v l 0) + 0) (test l) := by
    have enc := (L l).serializer (out.encode l) (out.read l)
    have get : Computable (L l).basis 0 (fun b : Bits 1 => b 0) :=
      ⟨.app 0, rfl, Nat.le_refl _⟩
    exact (enc.comp (net_compiles (bools l) (D l))).comp get
  have bound := secure q test
    ⟨_, ((Polynomial.const 1).add (pd.mul (p.add p))).add (Polynomial.const 0), typed⟩
  refine EpochBound.negligible_transfer _ _ _ ?_ bound src.sample.small
  intro l
  let z := disclose (c.corrupt l) (q l)
  have extra := approx l z (fun x => (D l).run x 0)
  simp only [programs, ViewCode.law, Protocol.acceptance_point, PrimitiveBoundary.mean_map, test]
  exact Rat.le_trans (Protocol.abs_triangle _ _ _) (Rat.add_le_add_left.mpr extra)

/-- Convert only the transcript, leaving the observer's fair bits alone. -/
private def adapt (f : Net n m) (D : Net (m+r) 1) : Net (n+r) 1 :=
  ((f.rewire fun i => .input (i.castAdd r)).parallel
    (.output fun j : Fin r => .input (j.natAdd n))).comp D

private theorem adapt_accept (f : Net n m) (D : Net (m+r) 1) (law : Law (Bits n)) :
    acceptBits law (adapt f D) = acceptBits (law.map f.run) D := by
  simp [acceptBits, adapt, PrimitiveBoundary.mean_map]

/-- Any polynomial-size deterministic conversion to another public format
    can be appended to the simulator and prepended to the distinguisher.
    Agreement is needed only on real samples. In particular the conversion
    does not have to recognize malformed simulated transcripts. -/
theorem ViewCode.convert {w : Nat → Nat} (out : ViewCode (c := c) L real)
    (h : Private (c := c) (leakBits c) out.law)
    (encode : ∀ l, V l → Bits (w l)) (width : Polynomial w)
    (f : ∀ l, Net (out.width l) (w l)) (cost : Polynomial (fun l => (f l).size))
    (same : ∀ l q v, v ∈ (real l q).samples → (f l).run (out.encode l v) = encode l v) :
    Private (c := c) (leakBits c) (fun l q => (real l q).map (encode l)) := by
  obtain ⟨pi,_,S,sec⟩ := h
  let T : Sim (disclosureWidth c) w :=
    ⟨S.n,S.poly,fun l => (S.net l).comp (f l),
      by simpa only [Net.size_comp] using S.size.add cost⟩
  have obs l q : (out.law l q).map (f l).run = (real l q).map (encode l) := by
    simp only [ViewCode.law, Law.map, List.map_map]
    congr 1
    apply List.map_congr_left
    exact fun v hv => same l q v hv
  have sim l x : (S.law l x).map (f l).run = T.law l x := by
    simp only [T, Sim.law, Law.map, List.map_map, Function.comp_def, Net.run_comp]
  refine ⟨pi,width,T,fun q n pn D pd => ?_⟩
  have bound := sec q n pn (fun l => adapt (f l) (D l))
    (by simpa [adapt] using cost.add pd)
  simpa only [adapt_accept, obs, sim] using bound

end Shark.Nand
