import Shark.BlockStore

/-! The top-level simulation statement for a family of raw Appendix B
one-word epochs in the shared-output Gold, private-channel, random-mask
hybrid. Key and coin spaces, dimensions, adversaries and histories may vary
with the security parameter. The only advantage premises concern named
primitive tests and the size of the tag range. -/
namespace Shark.SecurityTheorem
open AppendixB
open StashDPF (Scheme Tag Word)
open EpochBound (probability NegligibleRate)

structure Parameters where
  n : Nat
  m : Nat
  k : Nat
  p : Nat
  w : Nat
  G : Type
  D : Type
  K : Type
  P : Type
  eqG : DecidableEq G
  store : Public n k w p G
  db : D → Tags.Table n m G
  stash : K → Fin n → G
  pad : P → Fin m → G
  tagDPF : Scheme (Tag p) (Tag p)
  wordDPF : Scheme (Tag p) (Word w)
  alphabet : NonemptyEnumeration G
  gShape : Circuits.Shape G
  dShape : Circuits.Shape D
  kShape : Circuits.Shape K
  pShape : Circuits.Shape P

instance (x : Parameters) : Circuits.Shape x.G := x.gShape
instance (x : Parameters) : Circuits.Shape x.D := x.dShape
instance (x : Parameters) : Circuits.Shape x.K := x.kShape
instance (x : Parameters) : Circuits.Shape x.P := x.pShape

instance (x : Parameters) : DecidableEq x.G := x.eqG

inductive Role | data (side : Beaver.Side) | dealer

variable (x : Parameters) (s : Role)
abbrev KeySpace : Type := match s with
  | .data _ => DataKeyTape x.n x.m x.D x.K x.P
  | .dealer => DealerKeyTape x.n x.m x.D x.K x.P
abbrev Tables : Type := match s with
  | .data _ => TagSetup.DataTape x.n x.m x.G
  | .dealer => TagSetup.DealerTape x.n x.m x.G x.D
abbrev Raw : Type := match s with
  | .data _ => RawEpoch.Tape x.tagDPF x.wordDPF x.n x.m x.k
  | .dealer => DealerCoins x.tagDPF x.wordDPF x.m x.k
abbrev Coins : Type := match s with
  | .data _ => DataCoins x.tagDPF x.wordDPF x.n x.m x.k
  | .dealer => DealerCoins x.tagDPF x.wordDPF x.m x.k
abbrev View : Type := match s with
  | .data _ => DataEpochView x.tagDPF x.wordDPF x.n x.m x.k x.G
  | .dealer => DealerEpochView x.tagDPF x.wordDPF x.n x.m x.k x.G x.D

structure Spaces where
  keys : NonemptyEnumeration (KeySpace x s)
  tables : NonemptyEnumeration (Tables x s)
  fullTables : NonemptyEnumeration (TagSetup.DataTape x.n x.m x.G)

structure Trial where
  query : Trace x.n x.m
  corrupt : Fin x.m → Bool
  splits : KeySpace x s → DealerEpoch.Splits x.n x.m x.p x.w
  collision : KeySpace x s → Raw x s → View x s
  Randomness : Type
  rawCoins : NonemptyEnumeration (Raw x s × Randomness)
  coins : NonemptyEnumeration (Coins x s × Randomness)
  test : Randomness → View x s → Bool

def simulate : Leakage x.n x.m → Tables x s → Coins x s → View x s :=
  match s with
  | .data side => dataSimulator x.tagDPF x.wordDPF x.store side
  | .dealer => dealerSimulator x.tagDPF x.wordDPF x.store x.db

def run : (t : Trial x s) → KeySpace x s → Raw x s → View x s := match s with
  | .data side => fun t => BlockStore.dataRun x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      side t.corrupt t.query t.collision
  | .dealer => fun t => BlockStore.dealerRun x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      t.corrupt t.query t.splits t.collision

def keyLoss : Spaces x s → Trial x s → Rat := match s with
  | .data side => fun e t => BlockStore.dataLoss x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      side t.query t.corrupt e.keys e.tables t.coins t.test
  | .dealer => fun e t => BlockStore.dealerLoss x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      t.query t.corrupt e.keys e.tables t.coins t.test

def dpfGame : Spaces x s → Trial x s → Nat → Rat := match s with
  | .data side => fun e t cut => probability e.keys t.coins
      (dataHybrid x.tagDPF x.wordDPF x.store x.db x.stash x.pad side t.query
        (disclose t.corrupt t.query) cut) t.test
  | .dealer => fun e t cut => probability e.keys t.coins
      (dealerHybrid x.tagDPF x.wordDPF x.store x.db x.stash x.pad t.query
        (disclose t.corrupt t.query) cut) t.test

/-- Advantage of the label-table distinguisher after all DPF keys have been
replaced. The dealer retains its genuine DB key in this test. -/
def tagTest : Spaces x s → Trial x s → Rat := match s with
  | .data side => fun e t => TagSetup.tableAdvantage e.keys e.tables t.coins
      (TagSetup.dataKeys x.db x.stash x.pad) fun u table => t.test u.2
        (dataEpoch x.tagDPF x.wordDPF side x.store (disclose t.corrupt t.query)
          (TagSetup.dataReal t.query table) u.1.setup u.1.slots
          (simulatedLookups x.tagDPF x.wordDPF (party side) u.1.dpf))
  | .dealer => fun e t => TagSetup.tableAdvantage e.keys e.tables t.coins
      (TagSetup.dealerKeys x.stash x.pad) fun u table => t.test u.2
        (dealerEpoch x.tagDPF x.wordDPF x.store (disclose t.corrupt t.query)
          (TagSetup.dealerReal x.db t.query table) u.1.slots
          (simulatedLookups x.tagDPF x.wordDPF .dealer u.1.dpf))

theorem keyLoss_eq (e : Spaces x s) (t : Trial x s) :
    keyLoss x s e t = losses (dpfGame x s e t) (4*x.m) + tagTest x s e t := by cases s <;> rfl

def collisionTest : Spaces x s → Rat := match s with
  | .data _ => fun e => TagSetup.tableAdvantage e.keys e.tables KeyCollisions.unitCoins
      (TagSetup.dataKeys x.db x.stash x.pad) (fun _ => KeyCollisions.eitherTable)
  | .dealer => fun e => TagSetup.tableAdvantage e.keys e.fullTables KeyCollisions.unitCoins
      (BlockStore.dealerTables x.db x.stash x.pad) (fun _ => KeyCollisions.eitherTable)

def birthday := 3 * TagSetup.birthdayRate (x.n+x.m) x.alphabet.tapes.length

def realProb (e : Spaces x s) (t : Trial x s) :=
  probability e.keys t.rawCoins (run x s t) t.test

def simProb (e : Spaces x s) (t : Trial x s)
    (sim : Leakage x.n x.m → Tables x s → Coins x s → View x s) :=
  probability e.tables t.coins (sim (disclose t.corrupt t.query)) t.test

theorem advantage (e : Spaces x s) (t : Trial x s) :
    (realProb x s e t - simProb x s e t (simulate x s)).abs ≤
      keyLoss x s e t + collisionTest x s e + birthday x := by
  cases s with
  | data side =>
    exact BlockStore.data_bound _ _ _ _ _ _ side e.keys e.tables x.alphabet t.corrupt t.query
      t.collision t.rawCoins t.coins t.test
  | dealer =>
    have h := BlockStore.dealer_bound x.tagDPF x.wordDPF x.store x.db x.stash x.pad e.keys e.tables
      e.fullTables x.alphabet t.corrupt t.query t.splits t.collision t.coins t.test
    have eq := EpochBound.change_on_good e.keys t.rawCoins t.coins (run x .dealer t) (run x .dealer t)
      (fun _ => false) (fun _ _ => ⟨Iso.refl _,fun _ => rfl⟩) t.test
    have z : TagSetup.badProbability e.keys (fun _ => false) = 0 := by
      simp [TagSetup.badProbability, Rat.div_def]
    rw [z] at eq
    have same (a b : Rat) (hh : (a-b).abs ≤ 0) : a=b := by unfold Rat.abs at hh; split at hh <;> grind only
    unfold realProb
    rw [same _ _ eq]
    exact h

/-- There is one simulator before any choices of honest history, colluding
clients, or randomized observer. The observer class is supplied by the
cryptographic instantiation. The assumptions bound the explicit 4m single-key
DPF tests and the tag-table PRF test, the collision-only PRF test, and the
birthday term respectively. None is a privacy assumption about Get. -/
theorem blockStore_security (cfg : Nat → Parameters) (role : Role) (space : ∀ l, Spaces (cfg l) role)
    (efficient : (∀ l, Trial (cfg l) role) → Prop)
    (keys : ∀ t, efficient t → NegligibleRate (fun l => keyLoss (cfg l) role (space l) (t l)))
    (collisions : NegligibleRate (fun l => collisionTest (cfg l) role (space l)))
    (range : NegligibleRate (fun l => birthday (cfg l))) :
    ∃ sim : ∀ l, Leakage (cfg l).n (cfg l).m → Tables (cfg l) role → Coins (cfg l) role → View (cfg l) role,
      ∀ t, efficient t → NegligibleRate (fun l =>
        (realProb (cfg l) role (space l) (t l) - simProb (cfg l) role (space l) (t l) (sim l)).abs) := by
  refine ⟨fun l => simulate (cfg l) role, fun t ht => ?_⟩
  apply EpochBound.negligible_transfer _ _ _ (fun l => advantage (cfg l) role (space l) (t l)) _ range
  exact EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl) (keys t ht) collisions

private theorem sum_bound (f : Nat → Rat) (n : Nat) (eps : Rat)
    (h : ∀ j < n, (f j - f (j+1)).abs ≤ eps) :
    losses f n ≤ n * eps := by
  induction n with
  | zero => simp [losses]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    simp only [losses, Rat.natCast_add, (show ((1 : Nat) : Rat) = 1 from rfl), Rat.add_mul, Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr a) (Rat.add_le_add_left.mpr b)

/-- Under the usual polynomial slot bound a uniform single-key advantage
bound remains negligible when summed over all four challenges per slot. -/
theorem polynomial_losses (count : Nat → Nat) (eps : Nat → Rat) (f : Nat → Nat → Rat)
    (slots : ∃ a z : Nat, ∀ l, count l ≤ a * l^z)
    (nonnegative : ∀ l, 0 ≤ eps l) (small : NegligibleRate eps)
    (localBound : ∀ l j, j < count l → (f l j - f l (j+1)).abs ≤ eps l) :
    NegligibleRate (fun l => losses (f l) (count l)) := by
  obtain ⟨a,z,cap⟩ := slots
  intro d c
  obtain ⟨N,h⟩ := small (z+d) (a*c)
  refine ⟨N,fun l hl => ?_⟩
  have h1 := sum_bound (f l) (count l) (eps l) (localBound l)
  have hc : (count l : Rat) ≤ (a : Rat) * (l^z : Nat) := by exact_mod_cast cap l
  have h2 := Rat.mul_le_mul_of_nonneg_right hc (nonnegative l)
  have hd : (0 : Rat) ≤ (l^d : Nat) := by exact_mod_cast Nat.zero_le _
  have hp : (0 : Rat) ≤ c := by exact_mod_cast Nat.zero_le _
  have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 h2) hd) hp
  have h4 := h l hl
  simp only [Nat.pow_add,Rat.natCast_mul] at h4
  grind only

/-- Single-key formulation of the top theorem. The DPF hypotheses concern
the two single-key experiments at each cut, identified by
AppendixB.challenge_atCut. Independent keyed functions and the real DB key
in the dealer view are accounted for by the two table distinguishers. -/
theorem security_of_primitives (cfg : Nat → Parameters) (role : Role) (space : ∀ l, Spaces (cfg l) role)
    (efficient : (∀ l, Trial (cfg l) role) → Prop)
    (slots : ∃ a z : Nat, ∀ l, 4*(cfg l).m ≤ a * l^z)
    (dpf : ∀ t, efficient t → ∃ eps : Nat → Rat, (∀ l, 0 ≤ eps l) ∧ NegligibleRate eps ∧
      ∀ l j, j < 4*(cfg l).m →
        (dpfGame (cfg l) role (space l) (t l) j - dpfGame (cfg l) role (space l) (t l) (j+1)).abs ≤ eps l)
    (tags : ∀ t, efficient t → NegligibleRate (fun l => tagTest (cfg l) role (space l) (t l)))
    (collisions : NegligibleRate (fun l => collisionTest (cfg l) role (space l)))
    (range : NegligibleRate (fun l => birthday (cfg l))) :
    ∃ sim : ∀ l, Leakage (cfg l).n (cfg l).m → Tables (cfg l) role → Coins (cfg l) role → View (cfg l) role,
      ∀ t, efficient t → NegligibleRate (fun l =>
        (realProb (cfg l) role (space l) (t l) - simProb (cfg l) role (space l) (t l) (sim l)).abs) := by
  apply blockStore_security cfg role space efficient _ collisions range
  intro t ht
  obtain ⟨eps,hpos,hnegl,hbounds⟩ := dpf t ht
  apply EpochBound.negligible_transfer _ (fun l => losses (dpfGame (cfg l) role (space l) (t l)) (4*(cfg l).m))
    (fun l => tagTest (cfg l) role (space l) (t l))
    (fun l => by rw [keyLoss_eq]; exact Rat.le_refl)
  · exact polynomial_losses _ eps _ slots hpos hnegl hbounds
  · exact tags t ht

end Shark.SecurityTheorem
