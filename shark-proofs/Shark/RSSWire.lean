import Shark.Iso

/-! Appendix B, Steps 3 and 9. Cyclic replicated sharing with one private
mask per edge. The two members of an edge hold the same mask. Coordinates
are in additive order (dealer, data server one, data server two). -/
namespace Shark.RSSWire

inductive Node | dealer | one | two

structure Edges (R : Type) where
  e01 : R
  e12 : R
  e20 : R

structure View (R : Type) where
  input : R
  previousMask : R
  nextMask : R
  sent : R
  received : R

variable {R : Type} [Lean.Grind.CommRing R]

def pieces (x : R × R) (e : Edges R) : R × R × R :=
  (e.e20 - e.e01, x.1 + e.e01 - e.e12, x.2 + e.e12 - e.e20)

theorem reconstruct (x : R × R) (e : Edges R) :
    (pieces x e).1 + (pieces x e).2.1 + (pieces x e).2.2 = x.1 + x.2 := by
  simp only [pieces]; grind only

def localInput (s : Node) (x : R × R) : R :=
  match s with | .dealer => 0 | .one => x.1 | .two => x.2

def real (s : Node) (x : R × R) (e : Edges R) : View R :=
  let (a,b,c) := pieces x e
  match s with
  | .dealer => ⟨0,e.e20,e.e01,a,c⟩
  | .one => ⟨x.1,e.e01,e.e12,b,a⟩
  | .two => ⟨x.2,e.e12,e.e20,c,b⟩

/-- Condition on both incident masks, even when the party knows the seeds
which generated them. Only the mask on the opposite edge is reindexed. -/
def fill (s : Node) (prev next hidden : R) : Edges R :=
  match s with
  | .dealer => ⟨next,hidden,prev⟩
  | .one => ⟨prev,next,hidden⟩
  | .two => ⟨hidden,prev,next⟩

def simulate (input prev next received : R) : View R :=
  ⟨input,prev,next,input+prev-next,received⟩

theorem local_private (s : Node) (x : R × R) (prev next : R) :
    UniformEquivalent (fun h => real s x (fill s prev next h))
      (simulate (localInput s x) prev next) := by
  cases s with
  | dealer =>
    refine ⟨⟨fun h => x.2+h-prev, fun u => u+prev-x.2, ?_, ?_⟩, ?_⟩
    · intro; grind only
    · intro; grind only
    · intro; simp only [real, fill, pieces, simulate, localInput, View.mk.injEq]; grind only
  | one =>
    refine ⟨⟨fun h => h-prev, fun u => u+prev, ?_, ?_⟩, ?_⟩
    · intro; grind only
    · intro; grind only
    · intro; rfl
  | two =>
    refine ⟨⟨fun h => x.1+h-prev, fun u => u+prev-x.1, ?_, ?_⟩, ?_⟩
    · intro; grind only
    · intro; grind only
    · intro; rfl

end Shark.RSSWire
