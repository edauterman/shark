import Shark.BooleanGates
import Shark.UniformCost

/-! Structural gates for the concrete NAND basis.

    Reading a field of a record follows the corresponding tuple of wires.
    Constructing a record reuses its field wires. Tags and missing fields
    can also use constant pins. These operations introduce zero NAND gates,
    so any positive unit price in the typed gate catalogue suffices.
    We also prove linear bounds for multiplexing optional addresses
    and for the simulator’s other operations on optional values. -/
namespace Shark.Nand.BitLayout
open Circuits
open StashDPF (Scheme Tag Word)
variable {v : Nat → Nat}
variable {A B : Type} [Shape A] [Shape B]
variable (L : BitLayout)

private def Wires (f : A → B) : Prop :=
  ∀ p, Shape.reads L p →
    Shape.reads L (fun x => p (f x)) ∨ ∃ b, ∀ x, p (f x) = b

private theorem pinGate (h : 1 ≤ v 0) (f : A → B) (w : L.Wires f) : L.basis.Has f (v 0) := by
  refine (L.has_iff _ _).mpr ⟨h, ?_⟩
  intro X n e a ha
  refine ⟨n, .output Pin.input, Nat.zero_le _, ?_⟩
  intro p hp
  rcases w p hp with hq | ⟨b,hb⟩
  · exact ha _ hq
  · exact ⟨.fixed b, fun x => (hb (a x)).symm⟩

theorem oneHot (hn : n ≤ L.maxIndex) (p : Fin n → Bool) :
    L.reads p ↔ ∃ j, p = fun i => decide (i = j) := by
  change (if n ≤ L.maxIndex then _ else _) ↔ _
  simp [hn]

/-- The all-zero one-hot word represents absence, including at width zero. -/
theorem oneHotOption (hn : n ≤ L.maxIndex) (p : Option (Fin n) → Bool) :
    L.reads p ↔ ∃ j, p = fun x => decide (x = some j) := by
  constructor
  · rintro (⟨h,_⟩|⟨q,h,rfl⟩)
    · change decide (L.maxIndex < n) = true at h
      exact False.elim (Nat.not_lt_of_le hn (of_decide_eq_true h))
    · obtain ⟨j,rfl⟩ := (L.oneHot hn _).mp h
      exact ⟨j, by funext x; cases x <;> simp⟩
  · rintro ⟨j,rfl⟩
    exact .inr ⟨_, (L.oneHot hn _).mpr ⟨j,rfl⟩, by funext x; cases x <;> simp⟩

theorem wordMux (h : 1 ≤ v 0) (cost : w * 4 ≤ v 0) :
    MuxOps L.basis v (Word w) := by
  refine L.muxOps (fun a : Word w => fun i : Fin w => a.getLsbD i.val)
    (fun i => ⟨i, rfl⟩) ?_ h cost
  rintro p ⟨i,rfl⟩
  exact ⟨.input i, fun _ => rfl⟩

private theorem addrBit (hn : n ≤ L.maxIndex) (hm : m ≤ L.maxIndex) (a : Addr n m) :
    L.reads (fun b => decide (b = a)) := by
  cases a with
  | inl j =>
    refine .inr (.inl ⟨_, (L.oneHot hn _).mpr ⟨j,rfl⟩, ?_⟩)
    funext b
    cases b <;> simp
  | inr j =>
    refine .inr (.inr ⟨_, (L.oneHot hm _).mpr ⟨j,rfl⟩, ?_⟩)
    funext b
    cases b <;> simp

/-- With one-hot indices, comparing a physical address to a constant reads
    the corresponding bit in the appropriate branch of the sum. The bit
    is zero for an absent address and for an address in the other branch. -/
theorem addrOps (h : 1 ≤ v 0) (hn : n ≤ L.maxIndex) (hm : m ≤ L.maxIndex) :
    AddrOps L.basis v n m where
  eq a := by
    refine L.has_projection _ (fun p hp => ?_) h
    rw [(L.boolean _).mp hp]
    exact L.addrBit hn hm a
  is a := by
    refine L.has_projection _ (fun p hp => ?_) h
    rw [(L.boolean _).mp hp]
    refine .inr ⟨_, L.addrBit hn hm a, ?_⟩
    funext b
    cases b <;> simp

/-- The two leading bits say whether the address is present and which
    branch it belongs to. The remaining bits are the two one-hot vectors. -/
private def addrBits (a : Option (Addr n m)) : Bits (n + m + 2) :=
  Fin.cases a.isSome (Fin.cases (a.elim false (Sum.elim (fun _ => false) (fun _ => true)))
    (Fin.addCases
      (fun j => a.elim false (Sum.elim (fun i => decide (i = j)) (fun _ => false)))
      (fun j => a.elim false (Sum.elim (fun _ => false) (fun i => decide (i = j))))))

theorem addrMux (hn : n ≤ L.maxIndex) (hm : m ≤ L.maxIndex)
    (cost : (n + m + 2) * 4 ≤ v 0) : MuxOps L.basis v (Option (Addr n m)) := by
  refine L.muxOps addrBits ?_ ?_ (by omega) cost
  · intro i
    cases i using Fin.cases with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .inr ⟨_, .inl rfl, rfl⟩
      | succ i =>
        cases i using Fin.addCases with
        | left j =>
          simp only [addrBits, Fin.cases_succ, Fin.addCases_left]
          exact .inr ⟨_, .inr (.inl ⟨_, (L.oneHot hn _).mpr ⟨j,rfl⟩, rfl⟩), rfl⟩
        | right j =>
          simp only [addrBits, Fin.cases_succ, Fin.addCases_right]
          exact .inr ⟨_, .inr (.inr ⟨_, (L.oneHot hm _).mpr ⟨j,rfl⟩, rfl⟩), rfl⟩
  · rintro p (⟨_,rfl⟩|⟨q, (rfl | ⟨r,h,rfl⟩ | ⟨r,h,rfl⟩), rfl⟩)
    · exact ⟨.input 0, fun _ => rfl⟩
    · exact ⟨.input (Fin.succ 0), fun _ => rfl⟩
    · obtain ⟨j,rfl⟩ := (L.oneHot hn _).mp h
      refine ⟨.input (j.castAdd m).succ.succ, fun a => ?_⟩
      simp only [Pin.run_input, addrBits, Fin.cases_succ, Fin.addCases_left, id_eq]
    · obtain ⟨j,rfl⟩ := (L.oneHot hm _).mp h
      refine ⟨.input (j.natAdd n).succ.succ, fun a => ?_⟩
      simp only [Pin.run_input, addrBits, Fin.cases_succ, Fin.addCases_right, id_eq]

/-- An enumeration of all readable bits, allowing repetitions. -/
private structure Fields (L : BitLayout) (A : Type) [Shape A] (n : Nat) where
  bit : Fin n → A → Bool
  reads : ∀ p, L.reads p ↔ ∃ i, p = bit i

private def wordFields (k : Nat) : Fields L (Word k) k :=
  ⟨fun j a => a.getLsbD j.val, fun _ => Iff.rfl⟩

private def Fields.prod {L : BitLayout} (a : Fields L A n) (b : Fields L B m) :
    Fields L (A × B) (n + m) where
  bit := Fin.addCases (fun i x => a.bit i x.1) (fun i x => b.bit i x.2)
  reads p := by
    constructor
    · rintro (⟨q,h,rfl⟩|⟨q,h,rfl⟩)
      · obtain ⟨j,rfl⟩ := (a.reads _).mp h
        exact ⟨j.castAdd m, by rw [Fin.addCases_left]⟩
      · obtain ⟨j,rfl⟩ := (b.reads _).mp h
        exact ⟨j.natAdd n, by rw [Fin.addCases_right]⟩
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left i => rw [Fin.addCases_left]; exact L.read_fst ((a.reads _).mpr ⟨i,rfl⟩)
      | right i => rw [Fin.addCases_right]; exact L.read_snd ((b.reads _).mpr ⟨i,rfl⟩)

private def viewFields (k w : Nat) : Fields L (ShareClientView k w)
    (k + (k + (k + (k + (w + (w + w)))))) := by
  let a := L.wordFields k
  let b := L.wordFields w
  let fields := a.prod (a.prod (a.prod (a.prod (b.prod (b.prod b)))))
  let f := fun x : ShareClientView k w =>
    (x.index, x.coins, x.queryFirst, x.querySecond, x.replyFirst, x.replySecond, x.output)
  refine ⟨fun i x => fields.bit i (f x), ?_⟩
  intro p
  constructor
  · rintro ⟨q,h,rfl⟩
    obtain ⟨i,rfl⟩ := (fields.reads _).mp h
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_, (fields.reads _).mpr ⟨i,rfl⟩, rfl⟩

private def optionBits (fs : Fields L A n) (x : Option A) : Bits (n + 1) :=
  Fin.cases x.isSome (fun i => x.elim false (fs.bit i))

private theorem optionMux (fs : Fields L A n) (tag : Shape.presence (A := A) L = true)
    (cost : (n + 1)*4 ≤ v 0) : MuxOps L.basis v (Option A) := by
  refine L.muxOps (L.optionBits fs) ?_ ?_ (by omega) cost
  · intro i
    cases i using Fin.cases with
    | zero => exact .inl ⟨tag,rfl⟩
    | succ j => exact .inr ⟨_, (fs.reads _).mpr ⟨j,rfl⟩, by simp [optionBits]⟩
  · rintro p (⟨_,rfl⟩|⟨q,h,rfl⟩)
    · exact ⟨.input 0, fun _ => rfl⟩
    · obtain ⟨j,rfl⟩ := (fs.reads _).mp h
      exact ⟨.input j.succ, fun _ => by simp [optionBits]⟩

/-- A single mux on the tagged representation implements either returning
    a default payload or guarding an optional value. -/
private theorem optionOps (fs : Fields L A n) (tag : Shape.presence (A := A) L = true)
    (cost : (n + 1)*4 ≤ v 0) : OptionOps L.basis v A := by
  have pos : 1 ≤ v 0 := by omega
  have mux := (L.has_iff _ _).mp (L.optionMux fs tag cost).mux
  constructor
  · refine L.has_projection _ (fun p hp => ?_) pos
    rw [(L.boolean _).mp hp]
    exact .inl ⟨tag,rfl⟩
  · intro d
    refine (L.has_iff _ _).mpr ⟨pos, ?_⟩
    intro X k e a ha
    have flag : L.Holds e (fun x => (a x).isSome) := by
      intro p hp
      rw [(L.boolean _).mp hp]
      exact ha _ (.inl ⟨tag,rfl⟩)
    obtain ⟨m,t,c,ht⟩ := mux.2 _ _ (L.hold_pair flag (L.hold_pair ha (L.hold_const e (some d))))
    refine ⟨m,t,c,fun p hp => ?_⟩
    obtain ⟨i,hi⟩ := ht _ (.inr ⟨p,hp,rfl⟩)
    refine ⟨i,fun x => ?_⟩
    rw [hi]
    dsimp only
    cases a x <;> rfl
  · refine (L.has_iff _ _).mpr ⟨pos, ?_⟩
    intro X k e a ha
    have flag : L.Holds e (fun x => (a x).1) := fun p hp => ha _ (L.read_fst hp)
    have payload : L.Holds e (fun x => some (a x).2) := by
      rintro p (⟨_,rfl⟩|⟨q,h,rfl⟩)
      · exact ⟨.fixed true,fun _ => rfl⟩
      · exact ha _ (L.read_snd h)
    exact mux.2 _ _ (L.hold_pair flag (L.hold_pair payload (L.hold_const e none)))

theorem optionClient (cost : (2*k + w + 1)*4 ≤ v 0) :
    OptionOps L.basis v (BitVec k × BitVec k × Word w) := by
  exact L.optionOps ((L.wordFields k).prod ((L.wordFields k).prod (L.wordFields w))) rfl (by omega)

theorem optionView (cost : (4*k + 3*w + 1)*4 ≤ v 0) :
    OptionOps L.basis v (ShareClientView k w) := by
  exact L.optionOps (L.viewFields k w) rfl (by omega)

theorem optionShare (cost : (k + 1)*4 ≤ v 0) :
    OptionOps L.basis v (BitVec k) :=
  L.optionOps (L.wordFields k) rfl cost

private theorem routeRight {S : Type} {f : S → A × B} {p : S → Bool}
    (route : ∃ q, Shape.reads L q ∧ p = fun a => q (f a).2) :
    ∃ q, Shape.reads L q ∧ p = fun a => q (f a) := by
  obtain ⟨q, hq, rfl⟩ := route
  exact ⟨_, L.read_snd hq, rfl⟩

variable (h : 1 ≤ v 0)
include h

/-- Field projections follow the tuple used by `Shape.via`. At each
    node the whole remaining tuple, its first member, or something
    in its tail can supply the requested bit. -/
local macro "field_gate" l:ident c:ident : tactic =>
  `(tactic| (refine has_projection $l _ ?_ $c
             intro p hp
             repeat' first
               | exact ⟨_, hp, rfl⟩
               | exact ⟨_, read_fst $l hp, rfl⟩
               | apply routeRight $l))

theorem wireOps {GW TW : Type} [Shape GW] [Shape TW] :
    WireOps L.basis v m GW TW where
  gold _ := pinGate L h _ (fun _ hp => False.elim hp)
  packet _ _ := pinGate L h _ (fun _ hp => False.elim hp)
  reverse := by
    apply pinGate L h
    intro p hp
    rcases hp with ⟨i,q,(⟨h,_⟩|⟨r,h,_⟩),_⟩
    · cases h
    · exact False.elim h

theorem laneOps (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) :
    LaneOps L.basis v T W where
  coin j := pinGate L h _ (fun q h => .inl ⟨j, q, h, rfl⟩)

theorem dpfWiring (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) :
    DPFWiring L.basis v T W where
  evaluator := pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  generator := pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  wireView := pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  dataSlot := by
    intro k
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  wordSlot := by
    intro k
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  slotQuery := by
    intro k
    field_gate L h
  slotDbTag := by
    intro k
    field_gate L h
  slotStashTag := by
    intro k
    field_gate L h
  slotOutput := by
    intro k
    field_gate L h
  wordReply := by
    intro k
    field_gate L h

theorem wiring : Wiring L.basis v where
  some := by
    intro A s
    apply pinGate L h
    rintro p (⟨_,rfl⟩|⟨q,h,rfl⟩)
    · exact .inr ⟨true, fun _ => rfl⟩
    · exact .inl h
  answer := by
    intro p w
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  handoffDealer := by
    intro w
    apply pinGate L h
    rintro p ⟨q,(rfl | ⟨r,h,rfl⟩ | ⟨r,h,rfl⟩),rfl⟩
    · exact .inr ⟨false, fun _ => rfl⟩
    · exact .inl h
    · exact .inr ⟨false, fun _ => rfl⟩
  handoffData := by
    intro w
    apply pinGate L h
    rintro p ⟨q,(rfl | ⟨r,h,rfl⟩ | ⟨r,h,rfl⟩),rfl⟩
    · exact .inr ⟨true, fun _ => rfl⟩
    · exact .inr ⟨false, fun _ => rfl⟩
    · exact .inl h
  cons := by
    intro A s
    apply pinGate L h
    rintro p ⟨⟨_|i,hi⟩,q,h,rfl⟩
    · rcases h with ⟨_,rfl⟩ | ⟨r,h,rfl⟩
      · exact .inr ⟨true, fun _ => rfl⟩
      · exact .inl (L.read_fst h)
    · exact .inl (L.read_snd (p := fun xs : List A => q xs[i]?) ⟨⟨i, Nat.lt_of_succ_lt hi⟩, q, h, rfl⟩)
  gateWire := by
    intro R s
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  selector := by
    intro R s
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  rssView := by
    intro R s
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  shareView := by
    intro q b
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  serverFirst := by
    intro q b
    apply pinGate L h
    rintro p ⟨q,(⟨_,rfl⟩ | ⟨r,(⟨s,h,rfl⟩|⟨s,h,rfl⟩),rfl⟩),rfl⟩
    · exact .inr ⟨true, fun _ => rfl⟩
    · exact .inr ⟨s false, fun _ => rfl⟩
    · exact .inl h
  serverSecond := by
    intro q b
    apply pinGate L h
    rintro p ⟨q,(⟨_,rfl⟩ | ⟨r,(⟨s,h,rfl⟩|⟨s,h,rfl⟩),rfl⟩),rfl⟩
    · exact .inr ⟨true, fun _ => rfl⟩
    · exact .inr ⟨s true, fun _ => rfl⟩
    · exact .inl h
  clientView := by
    intro q b
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  setupKeys := by
    intro n m p w
    field_gate L h
  setupDummy := by
    intro n m p w
    field_gate L h
  edges := by
    intro R s
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  partyFn := by
    intro A s
    apply pinGate L h
    rintro p ⟨i,q,h,rfl⟩
    cases i with
    | dealer => exact .inl (L.read_fst h)
    | one => exact .inl (L.read_snd (L.read_fst h))
    | two => exact .inl (L.read_snd (L.read_snd h))
  dealerWire := by
    intro R s k b
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  dealerClient := by
    intro R s k b
    field_gate L h
  sumElim := by
    intro A B C s
    apply pinGate L h
    rintro p ⟨i,q,h,rfl⟩
    cases i with
    | inl a => exact .inl (L.read_fst (p := fun f : A → C => q (f a)) ⟨a,q,h,rfl⟩)
    | inr b => exact .inl (L.read_snd (p := fun f : B → C => q (f b)) ⟨b,q,h,rfl⟩)
  goldData := by
    intro m k p
    apply pinGate L h
    rintro p ⟨q,(⟨_,rfl⟩|⟨r,h,rfl⟩),rfl⟩
    · exact .inr ⟨true, fun _ => rfl⟩
    · exact .inl h
  argQuery := by
    intro m k
    apply pinGate L h
    rintro p ⟨q,(rfl | ⟨r,h,rfl⟩ | ⟨r,h,rfl⟩),rfl⟩
    · exact .inr ⟨false, fun _ => rfl⟩
    · exact .inl h
    · exact .inr ⟨false, fun _ => rfl⟩
  dataView := by
    intro n m T s
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  dealerView := by
    intro n m T K s t
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)

theorem simWiring : EndToEnd.SimWiring L.basis v where
  rssTape := by
    intro R s
    exact pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)

theorem outputGates (M : Protocol.Model) : Protocol.OutputGates L.basis v M where
  known := pinGate L h _ (by rintro _ ⟨_,r,rfl⟩; exact .inl r)
  publicTags := by field_gate L h
  dbKey := by field_gate L h
  layout := by field_gate L h
  shareKey := by field_gate L h
  shareBlocks := by field_gate L h
  shareDummy := by field_gate L h

theorem uniformReads (x : EndToEnd.Parameters) : EndToEnd.UniformReads L.basis v x := by
  unfold EndToEnd.UniformReads
  repeat' first | apply And.intro | (constructor; field_gate L h)

set_option maxHeartbeats 500000 in
theorem tapeReads (x : EndToEnd.Parameters) : EndToEnd.TapeReads L.basis v x := by
  unfold EndToEnd.TapeReads
  repeat' first | apply And.intro | (constructor; field_gate L h)

end Shark.Nand.BitLayout
