import Shark.BitCompiler

/-! Elementary operations in the certified NAND basis. A record projection
    needs no NANDs. Equality and conditional selection have linear gate cost
    in the number of bits read. All three constructions allow arbitrary
    constants, repeated input wires and empty encodings. -/

namespace Shark.Nand.BitLayout
open Circuits
variable {A B C : Type} [Shape A] [Shape B] [Shape C] {L : BitLayout} {v : Nat → Nat}

private structure Cell (L : BitLayout) (f : A → B) (cost : Nat) : Prop where
  impl : L.Implements f cost

private theorem Cell.has {f : A → B} (h : Cell L f r) (positive : 1 ≤ s) (cost : r ≤ s) :
    L.basis.Has f s := by
  refine (L.has_iff f s).mpr ⟨positive, ?_⟩
  intro X n e a ha
  obtain ⟨m, net, c, out⟩ := h.impl e a ha
  exact ⟨m, net, Nat.le_trans c cost, out⟩

private theorem Cell.comp {f : A → B} {g : B → C} (h : Cell L f r) (k : Cell L g s) :
    Cell L (fun x => g (f x)) (r+s) := by
  constructor
  intro X n e a ha
  obtain ⟨m, d, cd, hd⟩ := h.impl e a ha
  obtain ⟨l, t, ct, ht⟩ := k.impl _ _ hd
  refine ⟨l, d.comp t, ?_, ?_⟩
  · rw [Net.size_comp]; exact Nat.add_le_add cd ct
  · simp only [Net.run_comp]; exact ht

private theorem Cell.pair {f : A → B} {g : A → C} (h : Cell L f r) (k : Cell L g s) :
    Cell L (fun x => (f x, g x)) (r+s) := by
  constructor
  intro X n e a ha
  obtain ⟨m, d, cd, hd⟩ := h.impl e a ha
  obtain ⟨l, t, ct, ht⟩ := k.impl e a ha
  refine ⟨m+l, d.parallel t, ?_, ?_⟩
  · rw [Net.size_parallel]; exact Nat.add_le_add cd ct
  · simp only [Net.run_parallel]
    exact L.hold_pair (L.hold_left hd _) (L.hold_right ht _)

variable (L)

/-- For instance, a field accessor simply projects input wires if every
    bit of that field is present in the enclosing record. -/
theorem has_projection (f : A → B) (read : ∀ p, L.reads p → L.reads (fun a => p (f a)))
    (cost : 1 ≤ s) : L.basis.Has f s := by
  refine (L.has_iff _ _).mpr ⟨cost, ?_⟩
  intro X n e a ha
  exact ⟨n, .output Pin.input, Nat.zero_le _, fun p hp => ha _ (read p hp)⟩

theorem read_fst {p : A → Bool} (h : L.reads p) :
    L.reads (fun a : A × B => p a.1) :=
  (L.product _).mpr (.inl ⟨_, h, rfl⟩)

theorem read_snd {p : B → Bool} (h : L.reads p) :
    L.reads (fun a : A × B => p a.2) :=
  (L.product _).mpr (.inr ⟨_, h, rfl⟩)

private theorem wire {f : A → Bool} (hf : L.reads f) : Cell L f 0 := by
  constructor
  intro X n e a ha
  refine ⟨n, .output Pin.input, Nat.le_refl _, fun p hp => ?_⟩
  rw [(L.boolean p).mp hp]
  exact ha _ hf

private theorem nandPins {f g : A → Bool} (hf : L.reads f) (hg : L.reads g) :
    Cell L (fun a => !(f a && g a)) 1 := by
  constructor
  intro X n e a ha
  obtain ⟨i,hi⟩ := ha _ hf
  obtain ⟨j,hj⟩ := ha _ hg
  refine ⟨1, .nand i j (.output fun _ => .input 0), Nat.le_refl _, fun p hp => ?_⟩
  rw [(L.boolean p).mp hp]
  refine ⟨.input 0, fun x => ?_⟩
  simp only [Pin.run_input, Net.run, push, wireCons_zero, hi, hj, id_eq]

private theorem nandImpl :
    Cell L (fun b : Bool × Bool => !(b.1 && b.2)) 1 :=
  L.nandPins (L.read_fst ((L.boolean id).mpr rfl)) (L.read_snd ((L.boolean id).mpr rfl))

theorem has_nand (cost : 1 ≤ s) :
    L.basis.Has (fun b : Bool × Bool => !(b.1 && b.2)) s :=
  L.nandImpl.has cost cost

private theorem notImpl : Cell L (fun b : Bool => !b) 1 := by
  have e : (fun b : Bool => !b) = (fun b => !(id b && id b)) := by
    funext b; cases b <;> rfl
  rw [e]
  exact L.nandPins ((L.boolean id).mpr rfl) ((L.boolean id).mpr rfl)

variable {L}

private theorem Cell.nand {f g : A → Bool} (h : Cell L f r) (k : Cell L g s) :
    Cell L (fun a => !(f a && g a)) (r+s+1) :=
  (h.pair k).comp L.nandImpl

private theorem Cell.neg {f : A → Bool} (h : Cell L f r) :
    Cell L (fun a => !(f a)) (r+1) :=
  h.comp L.notImpl

private theorem Cell.and {f g : A → Bool} (h : Cell L f r) (k : Cell L g s) :
    Cell L (fun a => f a && g a) (r+s+2) := by
  simpa only [Bool.not_not] using (h.nand k).neg

variable (L)

/-- NOT costs one NAND, AND costs two and OR costs three. -/
theorem boolOps (cost : 3 ≤ v 0) : BoolOps L.basis v := by
  have a : Cell L (fun b : Bool × Bool => b.1) 0 := L.wire (L.read_fst ((L.boolean id).mpr rfl))
  have b : Cell L (fun b : Bool × Bool => b.2) 0 := L.wire (L.read_snd ((L.boolean id).mpr rfl))
  refine ⟨?_, (a.and b).has (by omega) (by omega), L.notImpl.has (by omega) (by omega)⟩
  have bridge : (fun p : Bool × Bool => p.1 || p.2) = (fun p => !(!p.1 && !p.2)) := by
    funext ⟨x,y⟩; cases x <;> cases y <;> rfl
  rw [bridge]
  exact (a.neg.nand b.neg).has (by omega) cost

/-- Bundle independently computed bits. The output can reuse live wires,
    including any fixed constants. -/
private theorem bits (f : A → Bits w) (each : ∀ j, Cell L (fun a => f a j) c) :
    Cell L f (w * c) := by
  induction w with
  | zero =>
    constructor
    intro X n e a _
    refine ⟨0, .output Fin.elim0, Nat.zero_le _, fun p hp => ?_⟩
    obtain ⟨i,_⟩ := (L.array p).mp hp
    exact i.elim0
  | succ w ih =>
    constructor
    intro X n e a h
    have tail := ih (fun a i => f a i.succ) (fun i => each i.succ)
    obtain ⟨m,d,cd,hd⟩ := (each 0).impl e a h
    obtain ⟨k,t,ct,ht⟩ := tail.impl e a h
    refine ⟨m+k, d.parallel t, ?_, ?_⟩
    · rw [Net.size_parallel, Nat.succ_mul]
      omega
    · simp only [Net.run_parallel]
      intro p hp
      obtain ⟨i,q,hq,rfl⟩ := (L.array p).mp hp
      cases i using Fin.cases with
      | zero => exact L.hold_left hd _ q hq
      | succ i => exact L.hold_right (L.hold_app ht i) _ q hq

private theorem encoded {f : A → B} (enc : B → Bits w)
    (out : L.Holds enc id) (bits : Cell L (fun a => enc (f a)) c) : Cell L f c := by
  constructor
  intro X n e a ha
  obtain ⟨m,d,cd,hd⟩ := bits.impl e a ha
  refine ⟨m,d,cd,fun p hp => ?_⟩
  obtain ⟨j,hj⟩ := out p hp
  cases j with
  | fixed b => exact ⟨.fixed b, fun x => hj (f (a x))⟩
  | input i =>
    obtain ⟨k,hk⟩ := L.hold_app hd i id ((L.boolean id).mpr rfl)
    exact ⟨k, fun x => (hk x).trans (hj (f (a x)))⟩

/-- One four-NAND selector per encoded bit. Completeness of these wires
    for output and access to them on input suffice. -/
theorem muxOps (enc : A → Bits w) (read : ∀ i, L.reads (fun a => enc a i))
    (out : L.Holds enc id) (positive : 1 ≤ v 0) (cost : w * 4 ≤ v 0) :
    MuxOps L.basis v A := by
  let choose := fun a : Bool × A × A => bif a.1 then a.2.1 else a.2.2
  have bitCost (i : Fin w) : Cell L (fun a => enc (choose a) i) 4 := by
    have s : Cell L (fun a : Bool × A × A => a.1) 0 :=
      L.wire (L.read_fst ((L.boolean id).mpr rfl))
    have x : Cell L (fun a : Bool × A × A => enc a.2.1 i) 0 :=
      L.wire (L.read_snd (L.read_fst (read i)))
    have y : Cell L (fun a : Bool × A × A => enc a.2.2 i) 0 :=
      L.wire (L.read_snd (L.read_snd (read i)))
    have e : (fun a => enc (choose a) i) = (fun a =>
        !(!(a.1 && enc a.2.1 i) && !(!a.1 && enc a.2.2 i))) := by
      funext ⟨b,u,z⟩
      cases b <;> simp [choose]
    rw [e]
    exact (s.nand x).nand (s.neg.nand y)
  have mux := L.encoded (f := choose) enc out (L.bits _ bitCost)
  exact ⟨mux.has positive cost⟩

private theorem eqBit {f g : A → Bool} (h : L.reads f) (k : L.reads g) :
    Cell L (fun a => f a == g a) 6 := by
  have e : (fun a => f a == g a) =
      (fun a => !(f a && !g a) && !(!f a && g a)) := by
    funext a
    cases f a <;> cases g a <;> rfl
  rw [e]
  have x := L.wire h
  have y := L.wire k
  exact (x.nand y.neg).and (x.neg.nand y)

private theorem eqBits (enc : A → Bits w) (read : ∀ i, L.reads (fun a => enc a i))
    (is : List (Fin w)) :
    Cell L (fun a : A × A => is.all fun i => enc a.1 i == enc a.2 i) (is.length * 8) := by
  induction is with
  | nil =>
    constructor
    intro X n e a _
    exact ⟨0, .output Fin.elim0, Nat.zero_le _, L.hold_const _ true⟩
  | cons i is ih =>
    have head : Cell L (fun a : A × A => enc a.1 i == enc a.2 i) 6 :=
      L.eqBit (L.read_fst (read i)) (L.read_snd (read i))
    simp only [List.length_cons, List.all_cons]
    rw [show (is.length + 1) * 8 = 6 + is.length * 8 + 2 by omega]
    exact head.and ih

/-- Comparing the codewords suffices for equality. Six NANDs compare a
    bit pair and two NANDs accumulate the conjunction. -/
theorem eqOps [DecidableEq A] (enc : A → Bits w) (read : ∀ i, L.reads (fun a => enc a i))
    (inj : Function.Injective enc) (positive : 1 ≤ v 0) (cost : w * 8 ≤ v 0) :
    EqOps L.basis v A := by
  have e : (fun a : A × A => a.1 == a.2) =
      (fun a => (List.finRange w).all fun i => enc a.1 i == enc a.2 i) := by
    funext a
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, List.all_eq_true, List.mem_finRange, forall_const]
    exact ⟨fun h i => congrFun (congrArg enc h) i, fun h => inj (funext h)⟩
  constructor
  rw [e]
  exact (L.eqBits enc read (List.finRange w)).has positive (by simpa only [List.length_finRange] using cost)

end Shark.Nand.BitLayout
