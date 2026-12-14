import Shark.RawEpoch
import Shark.BlockWords

/-! Conditional vector payload extension of the data-server epoch. Each
extra word uses the scalar query, query sharing, issued and received DPF
keys, index shares, and tag gates. The database shares, row sharings, masked
helper transfers, word multiplication triples and reply masks have separate
coins. The extension samples its words conditional on the entire scalar
transcript, including the colluding clients' messages. -/
namespace Shark.VectorEpoch
open StashDPF (Scheme Tag Word)
open AppendixB (DataEpochView)
open ArithmeticWire (Triple Noise)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

/-- Re-evaluate the *received* scalar keys on another set of payload
shares. This operation uses only fields of the visible scalar transcript. -/
def replay (v : StashDPF.WireView T W) (rows : List (StashDPF.LocalRow p w))
    (helper : Word w) :=
  let front : StashDPF.Front T W :=
    ⟨v.generator.incoming,v.generator.seeds,v.left.masks,v.right.masks⟩
  let keys : (l : StashDPF.Lane) → l.Key T W
    | .leftTag => v.left.received.1 | .leftWord => v.left.received.2
    | .rightTag => v.right.received.1 | .rightWord => v.right.received.2
  StashDPF.project T W v.role v.localQuery rows front keys helper

theorem replay_project (party : StashDPF.Party) (q : Tag p × Tag p)
    (a b : List (StashDPF.LocalRow p w)) (f : StashDPF.Front T W)
    (keys : (l : StashDPF.Lane) → l.Key T W) (x y : Word w) :
    replay T W (StashDPF.project T W party q a f keys x) b y =
      StashDPF.project T W party q b f keys y := by
  cases party <;> rfl

abbrev Base (n m w : Nat) := Tags.Table n m (Word w) × (Fin m → Word w)
abbrev RawEarly (n m w : Nat) := Base n m w × (Fin m → RSSWire.Edges (Word w))
abbrev SimEarly (n m w : Nat) := Base n m w × (Fin m → AppendixB.RssTape (Word w))
abbrev RawTape (n m w : Nat) :=
  (RawEarly n m w × (Fin m → Word w)) × (Fin m → Triple (Word w))
abbrev SimTape (n m w : Nat) :=
  (SimEarly n m w × (Fin m → Word w)) × (Fin m → Word w × Noise (Word w))

structure Slot (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) (k : Nat) where
  row : RSSWire.View (Word w)
  scan : StashDPF.WireView T W
  reply : ArithmeticWire.GateWire (Word w) × ShareView k w

variable [DecidableEq G] (f : RawEpoch.Fixed n m k p w G) (db : Fin n → Word w)

/-- One coordinate of the public database, leaving all addressing data
unchanged. The scalar epoch already carries the one shared tag-selector pair. -/
def fixed : RawEpoch.Fixed n m k p w G := {f with pub := {f.pub with database := db}}

def early (t : RawEpoch.Tape T W n m k) (a : RawEarly n m w) : RawEpoch.Early n m p k w :=
  let b := t.1.1.1
  (⟨{b.setup with blocks := a.1.1},fun i => {b.slot i with mask := a.1.2 i}⟩,
    fun i => ((t.1.1.2 i).1,a.2 i))

def rawWord (s : Beaver.Side) (t : RawEpoch.Tape T W n m k) (r : RawTape n m w) :=
  let g := fixed f db
  let e := early T W t r.1.1
  let slot (i : Fin m) : Slot T W k :=
    let d := ((t.1.2 i).1,r.1.2 i)
    let x := RawEpoch.inputs g T W s e i d
    ⟨RSSWire.real (RawEpoch.node s) (RawEpoch.payloadPair g s e.1 i) (e.2 i).2,
      RawEpoch.scan g T W s e i d,
      ArithmeticWire.wordReal s x.corrupt x.index x.query x.flagWord x.stashBlock x.dbBlock x.mask (r.2 i)⟩
  (r.1.1.1.1,slot)

/-- Postprocessing uses a fresh local table of payload shares and the
physical reads and disclosed corrupt requests already allowed to the role. -/
def simulateWord (s : Beaver.Side) (pub : AppendixB.Public n k w p G) (leak : Leakage n m)
    (v : DataEpochView T W n m k G) (u : SimTape n m w) :=
  let row (i : Fin m) := AppendixB.rss ((v.1.requests i).2.1.elim 0 u.1.1.1.1) (u.1.1.2 i)
  let slot (i : Fin m) : Slot T W k :=
    let base := v.2.2 i
    let rows := AppendixB.earlier i (fun j => (pub.label (v.1.requests j).2.2,AppendixB.pairOf (row j)))
    let scan := replay T W base.lookup rows (u.1.2 i)
    let out := scan.output.getD ⟨0,0,0⟩
    ⟨row i,scan,ArithmeticWire.wordSim s base.query out.flagWord out.block (row i).input
      (u.1.1.1.2 i) (AppendixB.client s pub (leak i) base.query) (u.2 i)⟩
  (u.1.1.1.1,slot)

def earlyIso (s : Beaver.Side) (t : RawEpoch.Tape T W n m k) : Iso (RawEarly n m w) (SimEarly n m w) :=
  RawEpoch.fiber (Iso.refl _) fun a => Iso.pi fun i =>
    RawEpoch.rssIso s (RawEpoch.payloadPair (fixed f db) s
      (early T W t (a,fun _ => ⟨0,0,0⟩)).1 i)

def helperIso (s : Beaver.Side) (t : RawEpoch.Tape T W n m k) (a : RawEarly n m w)
    (i : Fin m) : Iso (Word w) (Word w) :=
  let e := early T W t a
  let g := fixed f db
  let party := AppendixB.party s
  let ds := GetCorrect.helperWords T W party (RawEpoch.qparts g s e i)
    (RawEpoch.prevRows g s e i) (GetCorrect.partyCoins T W party (t.1.2 i).1)
  StashDPF.transferIso (match s with | .first => .left | .second => .right) ds.1 ds.2

def iso (s : Beaver.Side) (t : RawEpoch.Tape T W n m k) : Iso (RawTape n m w) (SimTape n m w) :=
  RawEpoch.fiber (RawEpoch.fiber (earlyIso T W f db s t) fun a => Iso.pi (helperIso T W f db s t a))
    fun mid => Iso.pi fun i =>
      let x := RawEpoch.inputs (fixed f db) T W s (early T W t mid.1) i ((t.1.2 i).1,mid.2 i)
      ArithmeticWire.wordIso s x.flagWord x.stashBlock x.dbBlock

/-- Holding the whole scalar tape fixed preserves correlations between the
new word and every previously observed message, including the DPF seeds
visible in the corrupt role's generator rotation. -/
theorem word_agrees (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Beaver.Side) (t : RawEpoch.Tape T W n m k) (r : RawTape n m w) :
    simulateWord T W s (fixed f db).pub (disclose f.corrupt f.trace) (RawEpoch.raw f T W s t)
      ((iso T W f db s t).toFun r) = rawWord T W f db s t r := by
  let g := fixed f db
  let e := early T W t r.1.1
  let u := (iso T W f db s t).toFun r
  let row (i : Fin m) := RSSWire.real (RawEpoch.node s) (RawEpoch.payloadPair g s e.1 i) (e.2 i).2
  have rowEq (i : Fin m) : AppendixB.rss (((RawEpoch.tags f).requests i).2.1.elim 0 u.1.1.1.1)
      (u.1.1.2 i) = row i := by
    have h := RawEpoch.rss_agrees s (RawEpoch.payloadPair g s e.1 i) (e.2 i).2
    rw [show ArithmeticWire.own s (RawEpoch.payloadPair g s e.1 i) =
      RawEpoch.ownWord g e.1 i from RawEpoch.own_sharing ..] at h
    exact h
  let rows i := AppendixB.earlier i (fun j => (f.pub.label ((RawEpoch.tags f).requests j).2.2,
    AppendixB.pairOf (row j)))
  have rowsEq (i : Fin m) : rows i = StashDPF.localRows (AppendixB.party s) (RawEpoch.prevRows g s e i) := by
    simp only [rows,RawEpoch.prevRows,StashDPF.localRows,AppendixB.earlier,List.map_map,
      Function.comp_def,RawEpoch.rparts, RawEpoch.parts_local,row]
    rfl
  let d (i : Fin m) := ((t.1.2 i).1,r.1.2 i)
  let scan (i : Fin m) := RawEpoch.scan g T W s e i (d i)
  have scansEq (i : Fin m) : replay T W (RawEpoch.scan f T W s t.1.1 i (t.1.2 i))
      (rows i) (u.1.2 i) = scan i := by
    rw [rowsEq]
    cases s <;> rfl
  apply Prod.ext
  · rfl
  funext i
  let x := RawEpoch.inputs g T W s e i (d i)
  let out := (scan i).output.getD ⟨0,0,0⟩
  have outEq : out = RawSlot.retained s x := by
    have h := RawEpoch.output_agrees g T W s e i (d i)
    change (RawEpoch.scan g T W s e i (d i)).output.getD _ = _
    rw [h]
    cases s <;> rfl
  have ax := RawEpoch.aux_eq g T W di si s e i (d i)
  have clientEq := congrArg RawSlot.DataLocal.client ax
  have queryEq := congrArg RawSlot.DataLocal.ownQuery ax
  have dbEq : (row i).input = ArithmeticWire.own s x.dbBlock := by cases s <;> rfl
  have gateEq := ArithmeticWire.word_data_sim s x.corrupt x.index x.query x.flagWord x.stashBlock x.dbBlock
    x.mask (r.2 i)
  have finalEq : ArithmeticWire.wordSim s (e.1.slot i).ownQuery out.flagWord out.block
      (row i).input x.mask (AppendixB.client s g.pub (disclose g.corrupt g.trace i) (e.1.slot i).ownQuery)
      (u.2 i) = ArithmeticWire.wordReal s x.corrupt x.index x.query x.flagWord x.stashBlock
        x.dbBlock x.mask (r.2 i) := by
    rw [outEq,dbEq,show (e.1.slot i).ownQuery = _ from queryEq,
      show AppendixB.client s g.pub (disclose g.corrupt g.trace i) _ = _ from
        (congrArg (AppendixB.client s g.pub (disclose g.corrupt g.trace i)) queryEq.symm).trans clientEq]
    exact gateEq
  dsimp only [simulateWord,rawWord]
  change Slot.mk (AppendixB.rss _ _) (replay T W _ _ _) _ = _
  dsimp only [u] at rowEq
  simp only [show (RawEpoch.raw f T W s t).1 = RawEpoch.tags f from rfl, rowEq]
  let complete (v : StashDPF.WireView T W) : Slot T W k :=
    let a := v.output.getD ⟨0,0,0⟩
    ⟨row i,v,ArithmeticWire.wordSim s (e.1.slot i).ownQuery a.flagWord a.block (row i).input x.mask
      (AppendixB.client s g.pub (disclose g.corrupt g.trace i) (e.1.slot i).ownQuery) (u.2 i)⟩
  exact (congrArg complete (scansEq i)).trans (congrArg (Slot.mk (row i) (scan i)) finalEq)

/-- The two honest-to-protocol flag shares in each ring agree across the
reference word and every extra word, before either data provider takes
its local projection. In particular the extra gates use the shared flag. -/
theorem shared_flags (s : Beaver.Side) (t : RawEpoch.Tape T W n m k)
    (a : RawEarly n m w) (i : Fin m) (h : Word w) :
    let x := RawEpoch.answers f T W s t.1.1 i (t.1.2 i)
    let y := RawEpoch.answers (fixed f db) T W s (early T W t a) i ((t.1.2 i).1,h)
    (BlockWords.flags x.1,BlockWords.flags x.2) = (BlockWords.flags y.1,BlockWords.flags y.2) := by
  let g := fixed f db
  let e := early T W t a
  let r j := RawEpoch.rparts f s t.1.1 j
  let v j := RawEpoch.rparts g s e j
  let rows : BlockWords.Rows 2 p w := AppendixB.earlier i fun j =>
    ((r j).1,fun party z => if z = 0 then (r j).2 party else (v j).2 party)
  let u : BlockWords.Block 2 w := fun z => if z = 0 then (t.1.2 i).2 else h
  have h0 : BlockWords.laneRows rows 0 = RawEpoch.prevRows f s t.1.1 i := by
    simp [BlockWords.laneRows,rows,RawEpoch.prevRows,r,AppendixB.earlier,List.map_map,Function.comp_def]
  have h1 : BlockWords.laneRows rows 1 = RawEpoch.prevRows g s e i := by
    simp [BlockWords.laneRows,rows,RawEpoch.prevRows,r,v,RawEpoch.rparts,AppendixB.earlier,
      List.map_map,Function.comp_def]
    intro _ _
    rfl
  have eq := BlockWords.common_flags T W (RawEpoch.qparts f s t.1.1 i) rows (t.1.2 i).1 u 0 1
  simp only [h0,h1] at eq
  exact eq

def raw (s : Beaver.Side) (words : Fin d → Fin n → Word w)
    (t : RawEpoch.Tape T W n m k × (Fin d → RawTape n m w)) :=
  (RawEpoch.raw f T W s t.1,fun j => rawWord T W f (words j) s t.1 (t.2 j))

/-- The same decoder extends a real scalar transcript, a keyed/DPF
hybrid transcript, or a leakage-only scalar simulator transcript. -/
def extend (s : Beaver.Side) (pub : AppendixB.Public n k w p G)
    (words : Fin d → Fin n → Word w) (leak : Leakage n m)
    (u : Fin d → SimTape n m w) (v : DataEpochView T W n m k G) :=
  (v,fun j => simulateWord T W s {pub with database := words j} leak v (u j))

/-- Every joint Boolean test of all coordinates can run the randomized
decoder on a single scalar challenge. There is one common conditional
change of the entire tape and no hybrid transition per added word. -/
theorem data_normalizes (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Beaver.Side) (words : Fin d → Fin n → Word w) :
    UniformEquivalent (raw T W f s words)
      (fun t : AppendixB.DataCoins T W n m k × (Fin d → SimTape n m w) =>
        extend T W s f.pub words (disclose f.corrupt f.trace) t.2 (RawEpoch.normalized f T W s t.1)) := by
  refine ⟨RawEpoch.fiber (RawEpoch.dataIso f T W di si s) (fun t => Iso.pi fun j => iso T W f (words j) s t),?_⟩
  intro t
  dsimp only [RawEpoch.fiber,Iso.pi,extend,raw]
  rw [RawEpoch.data_agrees f T W di si s]
  exact congrArg (_ , ·) (funext fun j => word_agrees T W f (words j) di si s t.1 (t.2 j))

end Shark.VectorEpoch
