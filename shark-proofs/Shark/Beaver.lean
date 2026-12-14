import Shark.Iso
import Std

namespace Shark.Beaver

abbrev Word (w : Nat) := BitVec w
abbrev Pair (w : Nat) := Word w × Word w

def reconstruct (x : Pair w) : Word w := x.1 + x.2

/-- Independent uniform dealer coins. The dealer's two additive shares of
`c = a*b` consist of `c₁` and the uniquely determined complement. -/
structure TripleTape (w : Nat) where
  a₁ : Word w
  b₁ : Word w
  c₁ : Word w
  a₂ : Word w
  b₂ : Word w
  deriving DecidableEq, Repr

def TripleTape.c₂ (t : TripleTape w) : Word w :=
  (t.a₁ + t.a₂) * (t.b₁ + t.b₂) - t.c₁

/-- The two data servers open the additive differences privately to one another. -/
def openings (t : TripleTape w) (x y : Pair w) : Pair w :=
  ⟨(x.1 - t.a₁) + (x.2 - t.a₂), (y.1 - t.b₁) + (y.2 - t.b₂)⟩

def gate (t : TripleTape w) (x y : Pair w) : Pair w :=
  let (d, e) := openings t x y
  ⟨d*e + d*t.b₁ + e*t.a₁ + t.c₁, d*t.b₂ + e*t.a₂ + t.c₂⟩

theorem gate_correct (t : TripleTape w) (x y : Pair w) :
    reconstruct (gate t x y) = reconstruct x * reconstruct y := by
  simp only [reconstruct, gate, openings, TripleTape.c₂]
  grind only

/-- The repaired selector uses one Beaver multiplication per word, computing
`db + flag * (stash - db)` on additive shares. -/
def rawMux (t : TripleTape w) (flag stash db : Pair w) : Pair w :=
  let z := gate t flag (stash.1 - db.1, stash.2 - db.2)
  ⟨db.1 + z.1, db.2 + z.2⟩

theorem rawMux_correct (t : TripleTape w) (flag stash db : Pair w) :
    reconstruct (rawMux t flag stash db) =
      reconstruct db + reconstruct flag * (reconstruct stash - reconstruct db) := by
  have h := gate_correct t flag (stash.1 - db.1, stash.2 - db.2)
  simp only [reconstruct, rawMux] at h ⊢
  grind only

theorem mux_selects (t : TripleTape w) (hit : Bool) (flag stash db : Pair w)
    (hf : reconstruct flag = if hit then 1 else 0) :
    reconstruct (rawMux t flag stash db) = if hit then reconstruct stash else reconstruct db := by
  rw [rawMux_correct, hf]
  cases hit <;> simp <;> grind only

def masked (raw : Pair w) (mask : Word w) : Pair w := (raw.1 + mask, raw.2 - mask)

theorem masked_correct (raw : Pair w) (mask : Word w) :
    reconstruct (masked raw mask) = reconstruct raw := by
  simp only [masked, reconstruct]
  grind only

/-- Uniform fresh mask ↔ uniform first share, conditional on all prior state. -/
def maskIso (before : Word w) : Shark.Iso (Word w) (Word w) where
  toFun r := before + r
  invFun s := s - before
  left_inv := by intro r; grind only
  right_inv := by intro s; grind only

/-- Full fixed dealer tape and the two actual client replies. On the simulator
side these are a fresh sharing of the selected value. The bijection on the
independent final mask shows exact equality of uniform finite distributions
for every fixed triple, even if the provisional shares are correlated
with the dealer. The data-server openings are private from this coalition. -/
theorem dealer_client_view (t : TripleTape w) (hit : Bool)
    (flag stash db : Pair w) (hf : reconstruct flag = if hit then 1 else 0) (mask : Word w) :
    (t, masked (rawMux t flag stash db) mask) =
      (t, let u := (maskIso (rawMux t flag stash db).1).toFun mask
          (u, (if hit then reconstruct stash else reconstruct db) - u)) := by
  rw [← mux_selects t hit flag stash db hf]
  simp only [masked, maskIso, reconstruct, Prod.mk.injEq, true_and]
  grind only

inductive Side | first | second

/-- The local triple shares and the two reconstructed differences. These five
words constitute the simulator's independent uniform tape for one gate. -/
structure GateCoins (w : Nat) where
  a : Word w
  b : Word w
  c : Word w
  d : Word w
  e : Word w

private def localCoins (side : Side) (x y : Pair w) (t : TripleTape w) : GateCoins w :=
  let (d, e) := openings t x y
  match side with
  | .first => ⟨t.a₁, t.b₁, t.c₁, d, e⟩
  | .second => ⟨t.a₂, t.b₂, t.c₂, d, e⟩

private def fromLocal (side : Side) (x y : Pair w) (s : GateCoins w) : TripleTape w :=
  let a' := reconstruct x - s.d
  let b' := reconstruct y - s.e
  match side with
  | .first => ⟨s.a, s.b, s.c, a' - s.a, b' - s.b⟩
  | .second => ⟨a' - s.a, b' - s.b, a' * b' - s.c, s.a, s.b⟩

def localIso (side : Side) (x y : Pair w) : Shark.Iso (TripleTape w) (GateCoins w) where
  toFun := localCoins side x y
  invFun := fromLocal side x y
  left_inv := by
    intro t
    cases t; cases side <;>
      simp only [localCoins, fromLocal, openings, TripleTape.c₂, reconstruct, TripleTape.mk.injEq] <;>
      grind only
  right_inv := by
    intro s
    cases s; cases side <;>
      simp only [localCoins, fromLocal, openings, TripleTape.c₂, reconstruct, GateCoins.mk.injEq] <;>
      grind only

def sideShare (side : Side) (x : Pair w) : Word w :=
  match side with | .first => x.1 | .second => x.2

structure GateView (w : Nat) where
  inputs : Pair w
  tripleAndOpenings : GateCoins w
  ownDifferences : Pair w
  peerDifferences : Pair w
  result : Word w

def gateView (side : Side) (x y : Pair w) (t : TripleTape w) : GateView w :=
  let first := (x.1 - t.a₁, y.1 - t.b₁)
  let second := (x.2 - t.a₂, y.2 - t.b₂)
  let (own, peer) := match side with | .first => (first, second) | .second => (second, first)
  ⟨(sideShare side x, sideShare side y), localCoins side x y t, own, peer,
   sideShare side (gate t x y)⟩

def simulateGate (side : Side) (ownX ownY : Word w) (s : GateCoins w) : GateView w :=
  let localTerm := s.d * s.b + s.e * s.a + s.c
  let output := match side with | .first => s.d * s.e + localTerm | .second => localTerm
  ⟨(ownX, ownY), s, (ownX - s.a, ownY - s.b), (s.d - (ownX - s.a), s.e - (ownY - s.b)), output⟩

/-- A single data server's gate transcript is exactly simulatable from its
own two input shares. This includes its full local triple, both parties'
difference shares, the openings, and its individual product-output share. -/
theorem data_server_gate_view (side : Side) (x y : Pair w) (t : TripleTape w) :
    gateView side x y t =
      simulateGate side (sideShare side x) (sideShare side y) ((localIso side x y).toFun t) := by
  cases side <;>
    simp only [gateView, simulateGate, localIso, localCoins, sideShare, gate,
               openings, GateView.mk.injEq, Prod.mk.injEq] <;>
    grind only

end Shark.Beaver
