import Shark.Beaver
import Shark.Shares

/-! Wire simulation for the arithmetic portion of one Get, conditional on
its input sharings. Tags use modular arithmetic on `Fin p` for nonzero p,
and block words use `BitVec w`. Both are commutative rings. No inverse or
field assumption is used in these gates. -/
namespace Shark.ArithmeticWire

open Beaver (Side)

abbrev Pair (R : Type) := R × R

structure Triple (R : Type) where
  a₁ : R
  b₁ : R
  c₁ : R
  a₂ : R
  b₂ : R

/-- Independent coordinates remaining after fixing the local output share. -/
structure Noise (R : Type) where
  a : R
  b : R
  d : R
  e : R

structure GateWire (R : Type) where
  inputs : Pair R
  tripleAB : Pair R
  tripleC : R
  sent : Pair R
  received : Pair R
  opened : Pair R
  out : R

variable {R : Type} [Lean.Grind.CommRing R]

def own (s : Side) (v : Pair R) := match s with | .first => v.1 | .second => v.2
def peer : Side → Side | .first => .second | .second => .first
def total (v : Pair R) := v.1 + v.2
def Triple.A (t : Triple R) : Pair R := (t.a₁,t.a₂)
def Triple.B (t : Triple R) : Pair R := (t.b₁,t.b₂)
def Triple.C (t : Triple R) : Pair R := (t.c₁,total t.A * total t.B - t.c₁)

private def cross (s : Side) (d e : R) : R := match s with
  | .first => d*e
  | .second => 0

def gateWire (s : Side) (x y : Pair R) (t : Triple R) : GateWire R :=
  let diff (i : Side) := (own i x - own i t.A, own i y - own i t.B)
  let d := (diff .first).1 + (diff .second).1
  let e := (diff .first).2 + (diff .second).2
  let a := own s t.A
  let b := own s t.B
  let c := own s t.C
  ⟨(own s x, own s y), (a,b), c, diff s, diff (peer s), (d,e),
    cross s d e + d*b + e*a + c⟩

/-- (outgoing, incoming) in the optimized exchange where server 2 sends
its difference shares to server 1, which returns the two clear differences.
It is a deterministic projection of the full local wire view. -/
def directionalMessages (s : Side) (v : GateWire R) : Pair R × Pair R :=
  match s with
  | .first => (v.opened, v.received)
  | .second => (v.sent, v.opened)

theorem gate_reconstruct (x y : Pair R) (t : Triple R) :
    (gateWire .first x y t).out + (gateWire .second x y t).out = total x * total y := by
  simp only [gateWire, own, Triple.A, Triple.B, Triple.C, total, cross]
  grind only

/-- Fixing the ideal local output z determines exactly one local c share
from the other four independent coins. All sent/received differences are
reconstructed consistently with the two local inputs. -/
def simulateGate (s : Side) (x y z : R) (u : Noise R) : GateWire R :=
  let sent := (x - u.a, y - u.b)
  ⟨(x,y), (u.a,u.b), z - (cross s u.d u.e + u.d*u.b + u.e*u.a),
    sent, (u.d - sent.1, u.e - sent.2), (u.d,u.e), z⟩

def gateCoords (s : Side) (x y : Pair R) (t : Triple R) : R × Noise R :=
  let v := gateWire s x y t
  (v.out, ⟨v.tripleAB.1, v.tripleAB.2, v.opened.1, v.opened.2⟩)

private def fromCoords (s : Side) (x y : Pair R) (p : R × Noise R) : Triple R :=
  let u := p.2
  let a := total x - u.d
  let b := total y - u.e
  let c := p.1 - (cross s u.d u.e + u.d*u.b + u.e*u.a)
  match s with
  | .first => ⟨u.a, u.b, c, a - u.a, b - u.b⟩
  | .second => ⟨a - u.a, b - u.b, a*b - c, u.a, u.b⟩

def gateIso (s : Side) (x y : Pair R) : Iso (Triple R) (R × Noise R) where
  toFun := gateCoords s x y
  invFun := fromCoords s x y
  left_inv := by
    intro t; cases t; cases s <;>
      simp only [gateCoords, fromCoords, gateWire, own, total, cross, Triple.A, Triple.B, Triple.C,
        Triple.mk.injEq] <;> grind only
  right_inv := by
    rintro ⟨z,⟨a,b,d,e⟩⟩; cases s <;>
      simp only [gateCoords, fromCoords, gateWire, own, total, cross, Triple.A, Triple.B, Triple.C,
        Prod.mk.injEq, Noise.mk.injEq] <;> grind only

theorem gate_conditioned (s : Side) (x y : Pair R) (t : Triple R) :
    let p := (gateIso s x y).toFun t
    simulateGate s (own s x) (own s y) p.1 p.2 = gateWire s x y t := by
  cases s <;> simp only [gateIso, gateCoords, simulateGate, gateWire, own, peer,
    GateWire.mk.injEq, Prod.mk.injEq] <;> grind only

def oneMinus (f : Pair R) : Pair R := (1 - f.1, -f.2)
def localOneMinus (s : Side) (f : R) : R := match s with
  | .first => 1 - f
  | .second => -f

structure SelectorWire (R : Type) where
  realProduct : GateWire R
  dummyProduct : GateWire R
  sentShare : R
  peerShare : R

def selected (f real dummy : Pair R) : R :=
  (1 - total f) * total real + total f * total dummy

def selectorShare (s : Side) (f real dummy : Pair R) (t : Triple R × Triple R) : R :=
  (gateWire s (oneMinus f) real t.1).out + (gateWire s f dummy t.2).out

def selectorReal (s : Side) (f real dummy : Pair R) (t : Triple R × Triple R) : SelectorWire R :=
  ⟨gateWire s (oneMinus f) real t.1, gateWire s f dummy t.2,
    selectorShare s f real dummy t, selectorShare (peer s) f real dummy t⟩

theorem selector_sum (s : Side) (f real dummy : Pair R) (t : Triple R × Triple R) :
    selectorShare s f real dummy t + selectorShare (peer s) f real dummy t =
      selected f real dummy := by
  have h := gate_reconstruct (oneMinus f) real t.1
  have h' := gate_reconstruct f dummy t.2
  cases s <;> simp only [selectorShare, peer, selected, oneMinus, total] at * <;> grind only

abbrev SelectorTape (R : Type) := (R × Noise R) × (R × Noise R)

private def sumIso : Iso (SelectorTape R) (SelectorTape R) where
  toFun x := (x.1, (x.1.1 + x.2.1, x.2.2))
  invFun x := (x.1, (x.2.1 - x.1.1, x.2.2))
  left_inv := by rintro ⟨⟨a,u⟩,⟨b,v⟩⟩; simp only [Prod.mk.injEq]; grind only
  right_inv := by rintro ⟨⟨a,u⟩,⟨b,v⟩⟩; simp only [Prod.mk.injEq]; grind only

def selectorIso (s : Side) (f real dummy : Pair R) : Iso (Triple R × Triple R) (SelectorTape R) :=
  ((gateIso s (oneMinus f) real).prod (gateIso s f dummy)).trans sumIso

/-- The second free scalar is the complete local share used in the opening.
It can be fixed from an outer simulation while all other coordinates remain
independent. The peer message is the opened tag minus that same share. -/
def selectorSim (s : Side) (localFlag localReal localDummy revealed : R) (u : SelectorTape R) :
    SelectorWire R :=
  ⟨simulateGate s (localOneMinus s localFlag) localReal u.1.1 u.1.2,
    simulateGate s localFlag localDummy (u.2.1 - u.1.1) u.2.2, u.2.1, revealed - u.2.1⟩

theorem selector_data_sim (s : Side) (f real dummy : Pair R) (t : Triple R × Triple R) :
    selectorSim s (own s f) (own s real) (own s dummy) (selected f real dummy)
      ((selectorIso s f real dummy).toFun t) = selectorReal s f real dummy t := by
  have first := gate_conditioned s (oneMinus f) real t.1
  have second := gate_conditioned s f dummy t.2
  have hm : localOneMinus s (own s f) = own s (oneMinus f) := by cases s <;> rfl
  simp only [selectorSim, selectorIso, Iso.trans, Iso.prod, sumIso, selectorReal, hm,
    SelectorWire.mk.injEq]
  refine ⟨first, ?_, rfl, ?_⟩
  · have cancel (a b : R) : a + b - a = b := by grind only
    simpa only [cancel] using second
  · change selected f real dummy - selectorShare s f real dummy t =
      selectorShare (peer s) f real dummy t
    have h := selector_sum s f real dummy t
    grind only

structure TagInputs (R : Type) where
  flag : Pair R
  dbTag : Pair R
  dbDummy : Pair R
  stashTag : Pair R
  stashDummy : Pair R

abbrev TagTriples (R : Type) := (Triple R × Triple R) × (Triple R × Triple R)

/-- Both selectors use the *same* flag shares and independent triple pairs. -/
theorem tag_wires_data (s : Side) (v : TagInputs R) :
    UniformEquivalent (fun t : TagTriples R =>
      (selectorReal s v.flag v.dbTag v.dbDummy t.1,
       selectorReal s v.flag v.stashTag v.stashDummy t.2))
    (fun u : SelectorTape R × SelectorTape R =>
      (selectorSim s (own s v.flag) (own s v.dbTag) (own s v.dbDummy)
         (selected v.flag v.dbTag v.dbDummy) u.1,
       selectorSim s (own s v.flag) (own s v.stashTag) (own s v.stashDummy)
         (selected v.flag v.stashTag v.stashDummy) u.2)) :=
  ⟨(selectorIso s v.flag v.dbTag v.dbDummy).prod (selectorIso s v.flag v.stashTag v.stashDummy),
   fun t => Prod.ext (selector_data_sim s v.flag v.dbTag v.dbDummy t.1)
                     (selector_data_sim s v.flag v.stashTag v.stashDummy t.2)⟩

theorem selected_bit (hit : Bool) (f real dummy : Pair R)
    (hf : total f = if hit then 1 else 0) :
    selected f real dummy = if hit then total dummy else total real := by
  cases hit <;> simp only [selected, hf, Bool.false_eq_true, ↓reduceIte] <;> grind only

abbrev W (b : Nat) := BitVec b

def difference (x y : Pair R) : Pair R := (x.1-y.1, x.2-y.2)

def rawWord (f stash db : Pair (W b)) (t : Triple (W b)) : Pair (W b) :=
  let term (s : Side) := own s db + (gateWire s f (difference stash db) t).out
  (term .first, term .second)

def wordValue (f stash db : Pair (W b)) : W b :=
  total db + total f * (total stash - total db)

theorem word_correct (f stash db : Pair (W b)) (t : Triple (W b)) :
    total (rawWord f stash db t) = wordValue f stash db := by
  have h := gate_reconstruct f (difference stash db) t
  simp only [total, difference, rawWord, own, wordValue] at *
  grind only

theorem word_selected (hit : Bool) (f stash db : Pair (W b))
    (hf : total f = if hit then 1 else 0) :
    wordValue f stash db = if hit then total stash else total db := by
  cases hit <;> simp only [wordValue, hf, Bool.false_eq_true, ↓reduceIte] <;> grind only

private def response (idx coins : W k) (left right : W b) : ShareClientView k b :=
  ⟨idx, coins, coins, idx-coins, left, right, left+right⟩

private def server (s : Side) (q : W k) (z mask : W b) : ShareServerView k b := match s with
  | .first => .first q z mask (z+mask)
  | .second => .second q z mask (z-mask)

/-- Local inputs to the word gate can also occur elsewhere in the Get view.
The corrupt client's two incoming messages here are the actual mask-adjusted
shares, and its request coins and sent query shares are retained. -/
def wordReal (s : Side) (corrupt : Bool) (idx query : W k) (f stash db : Pair (W b))
    (mask : W b) (t : Triple (W b)) : GateWire (W b) × ShareView k b :=
  let raw := rawWord f stash db t
  (gateWire s f (difference stash db) t,
    ⟨server s (own s (query,idx-query)) (own s raw) mask,
      if corrupt then some (response idx query (raw.1+mask) (raw.2-mask)) else none⟩)

/-- The simulator's first coordinate is the provisional share visible to
this data server. When the client is corrupt its allowed inputs supply the
requested index, client coins and public block. No honest index, hit bit, or
honest block is supplied to this decoder. -/
def wordSim (s : Side) (ownQuery : W k) (ownFlag ownStash ownDb mask : W b)
    (client : Option (W k × W k × W b)) (p : W b × Noise (W b)) :
    GateWire (W b) × ShareView k b :=
  (simulateGate s ownFlag (ownStash-ownDb) (p.1-ownDb) p.2,
    ⟨server s ownQuery p.1 mask, client.map fun (idx,query,block) =>
      match s with
      | .first => response idx query (p.1+mask) ((block-p.1)-mask)
      | .second => response idx query ((block-p.1)+mask) (p.1-mask)⟩)

private def shift (d : R) : Iso (R × Noise R) (R × Noise R) where
  toFun p := (d+p.1, p.2)
  invFun p := (p.1-d, p.2)
  left_inv := by rintro ⟨z,u⟩; simp only [Prod.mk.injEq]; grind only
  right_inv := by rintro ⟨z,u⟩; simp only [Prod.mk.injEq]; grind only

def wordIso (s : Side) (f stash db : Pair (W b)) : Iso (Triple (W b)) (W b × Noise (W b)) :=
  (gateIso s f (difference stash db)).trans (shift (own s db))

theorem word_data_sim (s : Side) (corrupt : Bool) (idx query : W k) (f stash db : Pair (W b))
    (mask : W b) (t : Triple (W b)) :
    wordSim s (own s (query,idx-query)) (own s f) (own s stash) (own s db) mask
      (if corrupt then some (idx,query,wordValue f stash db) else none)
      ((wordIso s f stash db).toFun t) = wordReal s corrupt idx query f stash db mask t := by
  have gateEq := gate_conditioned s f (difference stash db) t
  have diffEq : own s stash - own s db = own s (difference stash db) := by cases s <;> rfl
  have cancel (a z : W b) : a+z-a = z := by grind only
  have localEq : ((wordIso s f stash db).toFun t).1 = own s (rawWord f stash db t) := by
    cases s <;> rfl
  apply Prod.ext
  · simpa only [wordSim, wordReal, wordIso, Iso.trans, shift, cancel, diffEq] using gateEq
  · have val := word_correct f stash db t
    simp only [total] at val
    simp only [wordSim, wordReal, localEq]
    cases s <;> cases corrupt <;> simp only [own, Bool.false_eq_true, ↓reduceIte,
      Option.map_none, Option.map_some, ShareView.mk.injEq, Option.some.injEq, true_and]
    all_goals congr 1 <;> grind only

def roleOfSide : Side → ShareRole | .first => .first | .second => .second

/-- The same client/provider fields already retained in the epoch experiment
are produced by the arithmetic protocol. The first-share coordinate of that
experiment is instantiated with the output of the actual block mux. -/
theorem reply_matches_base (s : Side) (corrupt : Bool) (idx query : W k)
    (f stash db : Pair (W b)) (mask : W b) (t : Triple (W b)) :
    (wordReal s corrupt idx query f stash db mask t).2 =
      shareReal (roleOfSide s) corrupt idx (wordValue f stash db) (fun _ _ => 0)
        ⟨query,(rawWord f stash db t).1,mask⟩ := by
  have h := word_correct f stash db t
  simp only [total] at h
  have hr : wordValue f stash db - (rawWord f stash db t).1 = (rawWord f stash db t).2 := by
    grind only
  cases s <;> cases corrupt <;>
    simp only [wordReal, roleOfSide, own, server, shareReal, hr, Bool.false_eq_true, ↓reduceIte]
    <;> rfl

/-- Whole data-server arithmetic transcript for a nonzero tag modulus p:
four tag-field multiplications and one block-word multiplication, with five
independently sampled triples. Taking p prime specializes precisely to prime
field arithmetic, without interpreting a residue as arithmetic modulo 2^w.
The auxiliary inputs of the simulator are the server's local inputs, its
response mask, the two values legitimately opened to it, and any corrupt
client's own coins, index, and requested block. -/
theorem data_step_sim (p : Nat) [NeZero p] (s : Side) (v : TagInputs (Fin p))
    (corrupt : Bool) (idx query : W k) (f stash db : Pair (W b)) (mask : W b) :
    UniformEquivalent (fun t : TagTriples (Fin p) × Triple (W b) =>
      ((selectorReal s v.flag v.dbTag v.dbDummy t.1.1,
        selectorReal s v.flag v.stashTag v.stashDummy t.1.2),
       wordReal s corrupt idx query f stash db mask t.2))
    (fun u : (SelectorTape (Fin p) × SelectorTape (Fin p)) × (W b × Noise (W b)) =>
      ((selectorSim s (own s v.flag) (own s v.dbTag) (own s v.dbDummy)
          (selected v.flag v.dbTag v.dbDummy) u.1.1,
        selectorSim s (own s v.flag) (own s v.stashTag) (own s v.stashDummy)
          (selected v.flag v.stashTag v.stashDummy) u.1.2),
       wordSim s (own s (query,idx-query)) (own s f) (own s stash) (own s db) mask
         (if corrupt then some (idx,query,wordValue f stash db) else none) u.2)) := by
  obtain ⟨tagIso, htag⟩ := tag_wires_data s v
  exact ⟨tagIso.prod (wordIso s f stash db), fun t =>
    Prod.ext (htag t.1) (word_data_sim s corrupt idx query f stash db mask t.2)⟩

structure DealerView (R : Type) (k b : Nat) where
  tagTriples : TagTriples R
  appendTag : R
  wordTriple : Triple (W b)
  client : Option (ShareClientView k b)

/-- The shuffler receives the reconstructed append tag only; the private
selector openings and read tag are exchanged by the two data servers. -/
def dealerReal (v : TagInputs R) (tags : TagTriples R) (corrupt : Bool) (idx query : W k)
    (f stash db : Pair (W b)) (t : Triple (W b)) (mask : W b) : DealerView R k b :=
  let append := selectorShare .first v.flag v.stashTag v.stashDummy tags.2 +
    selectorShare .second v.flag v.stashTag v.stashDummy tags.2
  let raw := rawWord f stash db t
  ⟨tags, append, t, if corrupt then some (response idx query (raw.1+mask) (raw.2-mask))
    else none⟩

def dealerSim (tags : TagTriples R) (append : R) (t : Triple (W b))
    (client : Option (W k × W k × W b)) (left : W b) : DealerView R k b :=
  ⟨tags, append, t, client.map fun (idx,query,block) => response idx query left (block-left)⟩

theorem dealer_agrees (v : TagInputs R) (tags : TagTriples R) (corrupt : Bool) (idx query : W k)
    (f stash db : Pair (W b)) (t : Triple (W b)) (mask : W b) :
    dealerSim tags (selected v.flag v.stashTag v.stashDummy) t
      (if corrupt then some (idx,query,wordValue f stash db) else none)
      ((Beaver.maskIso (rawWord f stash db t).1).toFun mask) =
    dealerReal v tags corrupt idx query f stash db t mask := by
  have h := selector_sum .first v.flag v.stashTag v.stashDummy tags.2
  have hv := word_correct f stash db t
  simp only [total] at hv
  cases corrupt <;> simp only [dealerSim, dealerReal, ← h, peer, Beaver.maskIso,
    Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some]
  congr 2
  grind only

/-- Exact conditional simulation given the entire dealer tape for all five
triples. Only the fresh independent response mask is changed. -/
theorem dealer_sim (v : TagInputs R) (tags : TagTriples R) (corrupt : Bool) (idx query : W k)
    (f stash db : Pair (W b)) (t : Triple (W b)) :
    UniformEquivalent (dealerReal v tags corrupt idx query f stash db t)
      (dealerSim tags (selected v.flag v.stashTag v.stashDummy) t
        (if corrupt then some (idx,query,wordValue f stash db) else none)) := by
  exact ⟨Beaver.maskIso (rawWord f stash db t).1, dealer_agrees v tags corrupt idx query f stash db t⟩

end Shark.ArithmeticWire
