import Shark.Games

/-! Each adjacent pair of epoch hybrids is one run of the single-key DPF game.
    The adversary samples every other coin of the epoch itself, names the
    masked target and zero as its two points, and finishes the epoch with the
    one key it is handed. -/
namespace Shark.DPFReduction
open Tags (acceptProbability)
open StashDPF (Scheme Tag Word Lane)
open ChannelsRaw (Coordinates)
open Games (DPFAdversary laneAdvantage pairs accept_congr)
open AppendixB (atCut challengeLookup challengeRun challenge_atCut)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

abbrev Tapes (m : Nat) := Fin m → StashDPF.LookupTape T W

def setLane (l : Lane) (seeds : (j : Lane) → j.Coin T W) (c : l.Coin T W) :
    (j : Lane) → j.Coin T W :=
  fun j => if h : j = l then h ▸ c else seeds j

theorem setLane_same (l : Lane) (seeds : (j : Lane) → j.Coin T W) (c : l.Coin T W) :
    setLane T W l seeds c l = c := by simp [setLane]

theorem setLane_get (l : Lane) (seeds : (j : Lane) → j.Coin T W) :
    setLane T W l seeds (seeds l) = seeds := by
  funext j
  by_cases h : j = l
  · subst h; simp [setLane]
  · simp [setLane, h]

theorem setLane_set (l : Lane) (seeds : (j : Lane) → j.Coin T W) (c d : l.Coin T W) :
    setLane T W l (setLane T W l seeds c) d = setLane T W l seeds d := by
  funext j
  by_cases h : j = l
  · subst h; simp [setLane]
  · simp [setLane, h]

theorem setLane_others (l : Lane) (seeds : (j : Lane) → j.Coin T W) (c : l.Coin T W) :
    (fun (j : Lane) (_ : j ≠ l) => setLane T W l seeds c j) = fun j _ => seeds j := by
  funext j h
  simp [setLane, h]

/-- The generation coin of the key received on lane `l` in slot `i`. -/
def coinAt (i : Fin m) (l : Lane) (d : Tapes T W m) : l.Coin T W := (d i).1.2 l

def setCoin (i : Fin m) (l : Lane) (d : Tapes T W m) (c : l.Coin T W) : Tapes T W m :=
  fun j => if j = i then (((d j).1.1, setLane T W l (d j).1.2 c), (d j).2) else d j

theorem coinAt_setCoin (i : Fin m) (l : Lane) (d : Tapes T W m) (c : l.Coin T W) :
    coinAt T W i l (setCoin T W i l d c) = c := by
  simp [coinAt, setCoin, setLane_same]

theorem setCoin_coinAt (i : Fin m) (l : Lane) (d : Tapes T W m) :
    setCoin T W i l d (coinAt T W i l d) = d := by
  funext j
  by_cases h : j = i
  · subst h; simp [setCoin, coinAt, setLane_get]
  · simp [setCoin, h]

theorem setCoin_setCoin (i : Fin m) (l : Lane) (d : Tapes T W m) (c e : l.Coin T W) :
    setCoin T W i l (setCoin T W i l d c) e = setCoin T W i l d e := by
  funext j
  by_cases h : j = i
  · subst h; simp [setCoin, setLane_set]
  · simp [setCoin, h]

theorem setCoin_front (i : Fin m) (l : Lane) (d : Tapes T W m) (c : l.Coin T W) :
    (setCoin T W i l d c i).1.1 = (d i).1.1 := by simp [setCoin]

theorem setCoin_helper (i : Fin m) (l : Lane) (d : Tapes T W m) (c : l.Coin T W) :
    (setCoin T W i l d c i).2 = (d i).2 := by simp [setCoin]

theorem setCoin_outside (i : Fin m) (l : Lane) (d : Tapes T W m) (c : l.Coin T W) :
    (fun (j : Fin m) (_ : j ≠ i) => setCoin T W i l d c j) = fun j _ => d j := by
  funext j h
  simp [setCoin, h]

theorem setCoin_others (i : Fin m) (l : Lane) (d : Tapes T W m) (c : l.Coin T W) :
    (fun (j : Lane) (_ : j ≠ l) => (setCoin T W i l d c i).1.2 j) = fun j _ => (d i).1.2 j := by
  have h : (setCoin T W i l d c i).1.2 = setLane T W l (d i).1.2 c := by simp [setCoin]
  rw [h]
  exact setLane_others T W l _ c

/-- Focus a tape on one generation coin. -/
def coinLens (L : Coordinates U (Tapes T W m)) (i : Fin m) (l : Lane) :
    Coordinates U (l.Coin T W) where
  get u := coinAt T W i l (L.get u)
  put u c := L.put u (setCoin T W i l (L.get u) c)
  read_write a c := by simp only [L.read_write, coinAt_setCoin]
  write_read a := by simp only [setCoin_coinAt, L.write_read]
  overwrite a c d := by simp only [L.read_write, L.overwrite, setCoin_setCoin]

/-- All tapes that agree with a reference value on one coordinate, paired with
    independent side coins. -/
noncomputable def fiber (M : Coordinates U C) (c0 : C) (coins : NonemptyEnumeration (U × X)) :
    NonemptyEnumeration ({u : U // M.get u = c0} × X) :=
  let cover : TapeCover ({u : U // M.get u = c0} × X) :=
    ⟨coins.tapes.map fun ux => (⟨M.put ux.1 c0, M.read_write ..⟩, ux.2), fun y =>
      List.mem_map.mpr ⟨(y.1.1, y.2), coins.complete _, by
        have fix : M.put y.1.1 c0 = y.1.1 := by
          calc M.put y.1.1 c0 = M.put y.1.1 (M.get y.1.1) := by rw [y.1.2]
            _ = y.1.1 := M.write_read _
        exact Prod.ext (Subtype.ext fix) rfl⟩⟩
  let w := coins.tapes[0]'coins.positive
  cover.enumeration (⟨M.put w.1 c0, M.read_write ..⟩, w.2)

/-- Pull one coordinate out of a keyed uniform experiment. -/
def splitCoin (M : Coordinates U C) (c0 : C) :
    Iso (K × (U × X)) (C × (K × ({u : U // M.get u = c0} × X))) where
  toFun z := (M.get z.2.1, (z.1, (⟨M.put z.2.1 c0, M.read_write ..⟩, z.2.2)))
  invFun y := (y.2.1, (M.put y.2.2.1.1 y.1, y.2.2.2))
  left_inv z := by simp only [M.overwrite, M.write_read]
  right_inv := by
    rintro ⟨c, k, ⟨u, hu⟩, x⟩
    have fix : M.put (M.put u c) c0 = u := by rw [M.overwrite, ← hu, M.write_read]
    exact Prod.ext (M.read_write u c) (Prod.ext rfl (Prod.ext (Subtype.ext fix) rfl))

section Cut
variable {K U X V : Type} {m : Nat} (L : Coordinates U (Tapes T W m))
  (finish : K → U → AppendixB.Lookup m p w (StashDPF.WireView T W) → V)
  (target : K → Fin m → Tag p) (party : StashDPF.Party)
  (keys : NonemptyEnumeration K) (coins : NonemptyEnumeration (U × X)) (see : X → V → Bool)
  (i : Fin m) (l : Lane)

/-- Acceptance probability of the epoch hybrid in which the first `cut`
    received keys are for the point zero. -/
def cutGame (cut : Nat) : Rat :=
  EpochBound.probability keys coins
    (fun k u => finish k u (atCut T W cut party (target k) (L.get u))) see

/-- Everything the reduction samples for itself: the epoch's keys, its whole
    coin tape with the challenged generation coin pinned to a constant, and
    the observer's coins. -/
abbrev AdvCoins (K X : Type) (c0 : l.Coin T W) :=
  K × ({u : U // (coinLens T W L i l).get u = c0} × X)

def advPoints (c0 : l.Coin T W) (r : AdvCoins T W L i l K X c0) : Tag p × Tag p :=
  (StashDPF.maskedPoint T W (target r.1 i) (L.get r.2.1.1 i).1.1 l, 0)

def advGuess (c0 : l.Coin T W) (r : AdvCoins T W L i l K X c0) (key : l.Key T W) : Bool :=
  see r.2.2 (finish r.1 r.2.1.1 (challengeLookup T W i l party (target r.1)
    (fun j _ => L.get r.2.1.1 j) (L.get r.2.1.1 i).1.1 (L.get r.2.1.1 i).2
    (fun j _ => (L.get r.2.1.1 i).1.2 j) key))

noncomputable def adversary (c0 : l.Coin T W) : DPFAdversary (Tag p) (l.Key T W) where
  Coins := AdvCoins T W L i l K X c0
  coins := pairs keys (fiber (coinLens T W L i l) c0 coins)
  points := advPoints T W L target i l c0
  guess := advGuess T W L finish target party see i l c0

theorem cut_world (stable : ∀ k u d, finish k (L.put u d) = finish k u)
    (gen : NonemptyEnumeration (l.Coin T W)) (c0 : l.Coin T W) (b : Bool) :
    cutGame T W L finish target party keys coins see (4*i.val + l.ord + b.toNat) =
      acceptProbability gen (adversary T W L finish target party keys coins see i l c0).coins id
        (fun r c => advGuess T W L finish target party see i l c0 r
          (StashDPF.receiveKey T W l
            (if b then 0 else StashDPF.maskedPoint T W (target r.1 i) (L.get r.2.1.1 i).1.1 l) c)) := by
  unfold cutGame EpochBound.probability
  apply accept_congr keys coins gen _ id _ id _ (splitCoin (coinLens T W L i l) c0)
  intro k ux
  show _ = see ux.2 (finish k ux.1 (atCut T W (4*i.val + l.ord + b.toNat) party (target k) (L.get ux.1)))
  rw [← challenge_atCut]
  simp only [splitCoin, coinLens, advGuess, challengeRun, id_eq, L.read_write, stable,
    setCoin_front, setCoin_helper, setCoin_outside, setCoin_others]
  rfl

/-- The gap between two adjacent hybrids is exactly the single-key advantage
    of the explicit adversary above. -/
theorem cut_gap (stable : ∀ k u d, finish k (L.put u d) = finish k u)
    (gen : NonemptyEnumeration (l.Coin T W)) (c0 : l.Coin T W) :
    (cutGame T W L finish target party keys coins see (4*i.val + l.ord) -
      cutGame T W L finish target party keys coins see (4*i.val + l.ord + 1)).abs =
    laneAdvantage T W l gen (adversary T W L finish target party keys coins see i l c0) := by
  have h0 := cut_world T W L finish target party keys coins see i l stable gen c0 false
  have h1 := cut_world T W L finish target party keys coins see i l stable gen c0 true
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] at h0 h1
  rw [h0, h1]
  rfl

end Cut

/-- Every cut below `4m` is a slot and one of its four lanes. -/
theorem cut_cases (j m : Nat) (h : j < 4*m) : ∃ (i : Fin m) (l : Lane), j = 4*i.val + l.ord := by
  have hi : j / 4 < m := by omega
  have eq : j = 4*(j/4) + j % 4 := by omega
  match hm : j % 4 with
  | 0 => exact ⟨⟨j/4, hi⟩, .leftTag, by simp only [Lane.ord]; omega⟩
  | 1 => exact ⟨⟨j/4, hi⟩, .leftWord, by simp only [Lane.ord]; omega⟩
  | 2 => exact ⟨⟨j/4, hi⟩, .rightTag, by simp only [Lane.ord]; omega⟩
  | 3 => exact ⟨⟨j/4, hi⟩, .rightWord, by simp only [Lane.ord]; omega⟩
  | n+4 => omega

end Shark.DPFReduction
