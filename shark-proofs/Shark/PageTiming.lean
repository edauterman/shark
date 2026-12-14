import Shark.Archive

namespace Shark.Archive.PageTiming

/-- One metadata store; a fixed bootstrap slot and one equally sized slot in
each of two rounds. The public DB/encoding are shared by both pages. -/
abbrev cfg (_ : Fin 1) : Store :=
  ⟨2, 3, 1, 1, 1, fun i => BitVec.ofNat 1 i.val, fun _ => 0⟩

def publicInput (_ : Bool) : PageLeak := ⟨100, 0⟩

private def issued (page : Bool) (slot : Fin 3) : Nat :=
  if slot.val = 0 then 100 else if slot.val = 1 then 110 else if page then 125 else 120

def schedule (page : Bool) : Schedule cfg where
  slots := fun _ _ i =>
    ⟨if i.val = 0 then .bootstrap else .round (i.val-1), issued page i, issued page i + 1⟩
  wire := (List.finRange 3).flatMap fun i =>
    [⟨issued page i, 0, 1, 48⟩, ⟨issued page i + 1, 1, 0, 48⟩]

/-- The two fixed traces differ in their private block address. All
cryptographic and padding randomness still passes through the real wrapper. -/
def observed (page : Bool) : Tapes cfg → View cfg :=
  realBrowse .first (schedule page) (fun _ _ _ _ _ _ _ => 0) (fun _ _ _ => false)
    (fun _ _ _ => if page then (1 : Fin 2) else 0)

def test (v : View cfg) : Bool := decide ((v.schedule.slots 0 0 2).issueTime = 125)

theorem same_leak : publicInput false = publicInput true := rfl

/-- Identical counts, endpoints and message sizes across every round; only
the final round's timestamps differ. This is a permitted count-only schedule
example, not a measurement of an actual browser. -/
theorem same_shape :
    (∀ i, ((schedule false).slots 0 0 i).phase = ((schedule true).slots 0 0 i).phase) ∧
    (schedule false).wire.map (fun e => (e.sender,e.recipient,e.bytes)) =
      (schedule true).wire.map (fun e => (e.sender,e.recipient,e.bytes)) :=
  ⟨fun _ => rfl, rfl⟩

theorem distinguishes_every_tape (t : Tapes cfg) :
    test (observed false t) = false ∧ test (observed true t) = true := ⟨rfl,rfl⟩

/-- Consequently the acceptance probabilities are zero and one for every
nonempty uniform enumeration; even its ordering and multiplicities do not
matter. -/
theorem counts (tapes : List (Tapes cfg)) :
    tapes.countP (fun t => test (observed false t)) = 0 ∧
    tapes.countP (fun t => test (observed true t)) = tapes.length := by
  simp only [(distinguishes_every_tape _).1, (distinguishes_every_tape _).2,
    List.countP_false, List.countP_true, Function.const_apply, and_self]

/-- A common simulator from the admitted leak is impossible even if it
chooses its own randomness type. A tape on the second page can be coupled
to the exact same simulator tape as the chosen first-page tape. -/
theorem no_timestamp_template_simulator (S : Type) :
    ¬ ∃ sim : PageLeak → S → View cfg, ∀ page,
        UniformEquivalent (observed page) (sim (publicInput page)) := by
  rintro ⟨sim, h⟩
  obtain ⟨e₀,h₀⟩ := h false
  obtain ⟨e₁,h₁⟩ := h true
  let t : Tapes cfg := fun _ _ => (((Iso.refl _,Iso.refl _), fun _ => 0), fun _ => ⟨0,0,0⟩)
  have other := h₁ (e₁.invFun (e₀.toFun t))
  rw [e₁.right_inv, ← same_leak, h₀] at other
  have bad := congrArg test other
  rw [(distinguishes_every_tape _).1, (distinguishes_every_tape _).2] at bad
  contradiction

end Shark.Archive.PageTiming
