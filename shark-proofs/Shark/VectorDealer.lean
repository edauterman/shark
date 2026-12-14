import Shark.VectorEpoch
import Shark.DealerEpoch

/-! The extra payload wires visible to a dealer and colluding clients
throughout a multiword epoch. The role observes the payload setup shares
it generated, its row-conversion wires, its actual two DPF scans, both
outgoing helper transfers, the triples it generated, and the two reply
messages of each colluding client. -/
namespace Shark.VectorDealer
open StashDPF (Scheme Tag Word)
open AppendixB (Public DealerCoins DealerEpochView)

structure SlotCoins (w : Nat) where
  row : AppendixB.RssTape (Word w)
  helper : Word w
  triple : ArithmeticWire.Triple (Word w)

abbrev Base (n m w : Nat) := Tags.Table n m (Word w) × (Fin m → SlotCoins w)
abbrev Tape (n m w : Nat) := Base n m w × (Fin m → Word w)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
variable (pub : Public n k w p G) (dbLabels stashLabels : Addr n m → G)
variable (layout : Layout n m) (q : Trace n m) (splits : DealerEpoch.Splits n m p w)
variable (key : D) (C : Fin m → Bool)

def projectCoins (t : DealerCoins T W m k) (u : Tape n m w) : DealerCoins T W m k where
  dpf i := ((t.dpf i).1,(u.1.2 i).helper)
  slots i := {t.slots i with
    rowRSS := (u.1.2 i).row
    word := (u.1.2 i).triple
    maskedReply := u.2 i}

def setup (layout : Layout n m) (db : Fin n → Word w) (first : Tags.Table n m (Word w)) :=
  fun a => GetCorrect.pair (shuffledBlock layout db a) (first a)

def rawWord (db : Fin n → Word w) (t : DealerCoins T W m k) (u : Tape n m w) :=
  let e := DealerEpoch.run T W {pub with database := db} dbLabels stashLabels layout q
    {splits with dbBlocks := u.1.1} key C (projectCoins T W t u)
  let slot (i : Fin m) :=
    let z := e.2 i
    (z.2.1,z.2.2.1,z.2.2.2.wordTriple,z.2.2.2.client)
  (setup layout db u.1.1,slot)

def simulateWord (db : Fin n → Word w) (leak : Leakage n m)
    (v : DealerEpochView T W n m k G D) (u : Tape n m w) :=
  let row i := AppendixB.rss 0 (u.1.2 i).row
  let slot (i : Fin m) :=
    let z := v.2 i
    let rows := AppendixB.earlier i fun j => (pub.label (v.1.appended j),AppendixB.pairOf (row j))
    let scan := VectorEpoch.replay T W z.2.2.1 rows (u.1.2 i).helper
    let coins := (z.2.2.2.client.map ShareClientView.coins).getD 0
    let aux := AppendixB.client .first {pub with database := db} (leak i) coins
    let msg := ArithmeticWire.dealerSim z.2.2.2.tagTriples z.2.2.2.appendTag (u.1.2 i).triple aux (u.2 i)
    (row i,scan,msg.wordTriple,msg.client)
  (setup v.1.layout db u.1.1,slot)

def rowIso (db : Fin n → Word w) (table : Tags.Table n m (Word w)) (i : Fin m) :
    Iso (SlotCoins w) (SlotCoins w) :=
  let e := DealerEpoch.localCoords
    (DealerEpoch.fetchedShares {pub with database := db} layout q {splits with dbBlocks := table} i)
  ⟨fun x => {x with row := e.toFun x.row},fun x => {x with row := e.invFun x.row},
    fun x => by simp only [Iso.left_inv],fun x => by simp only [Iso.right_inv]⟩

def iso (db : Fin n → Word w) (t : DealerCoins T W m k) : Iso (Tape n m w) (Tape n m w) :=
  RawEpoch.fiber (RawEpoch.fiber (Iso.refl _) fun table => Iso.pi (rowIso pub layout q splits db table))
    fun r => Iso.pi fun i => Beaver.maskIso (DealerEpoch.firstReply T W {pub with database := db}
      stashLabels layout q {splits with dbBlocks := r.1} (projectCoins T W t (r,fun _ => 0)) i)

def raw (words : Fin d → Fin n → Word w) (u : DealerCoins T W m k × (Fin d → Tape n m w)) :=
  (DealerEpoch.run T W pub dbLabels stashLabels layout q splits key C u.1,
    fun j => rawWord T W pub dbLabels stashLabels layout q splits key C (words j) u.1 (u.2 j))

def extend (words : Fin d → Fin n → Word w) (leak : Leakage n m)
    (u : Fin d → Tape n m w) (v : DealerEpochView T W n m k G D) :=
  (v,fun j => simulateWord T W pub (words j) leak v (u j))

/-- Conditional prediction of each extra word from the single dealer wire
transcript. The final masked client reply is uniform conditional on the
dealer's actual triple, the shared DPF keys and the entire scalar tape. -/
theorem word_agrees (good : Function.Injective stashLabels) (db : Fin n → Word w)
    (t : DealerCoins T W m k) (r : Tape n m w) :
    simulateWord T W pub db (disclose C q)
      (DealerEpoch.run T W pub dbLabels stashLabels layout q splits key C t)
      ((iso T W pub stashLabels layout q splits db t).toFun r) =
      rawWord T W pub dbLabels stashLabels layout q splits key C db t r := by
  let g : Public n k w p G := {pub with database := db}
  let split : DealerEpoch.Splits n m p w := {splits with dbBlocks := r.1.1}
  let c := projectCoins T W t r
  let u := (iso T W pub stashLabels layout q splits db t).toFun r
  let v := DealerEpoch.run T W pub dbLabels stashLabels layout q splits key C t
  let y i := DealerEpoch.fetchedShares g layout q split i
  let row i := RSSWire.real .dealer (y i) (DealerEpoch.edges (r.1.2 i).row)
  have rowEq (i : Fin m) : AppendixB.rss 0 (u.1.2 i).row = row i :=
    DealerEpoch.rss_view (y i) (r.1.2 i).row
  let rows i := AppendixB.earlier i fun j => (pub.label (v.1.appended j),AppendixB.pairOf (row j))
  have rowsEq (i : Fin m) : rows i = StashDPF.localRows .dealer (DealerEpoch.rows g stashLabels layout q split c.slots i) := by
    simp only [rows,row,DealerEpoch.rss_pair,StashDPF.localRows,DealerEpoch.rows,AppendixB.earlier,
      List.map_map,Function.comp_def]
    rfl
  let scan i := DealerEpoch.rawDPF T W g stashLabels layout q split c.slots i (c.dpf i)
  have scanEq (i : Fin m) : VectorEpoch.replay T W (v.2 i).2.2.1 (rows i) (u.1.2 i).helper = scan i := by
    rw [rowsEq]
    rfl
  apply Prod.ext
  · rfl
  funext i
  let a := DealerEpoch.answers T W g stashLabels layout q split c.slots i (c.dpf i)
  let tags := DealerEpoch.tagInputs g dbLabels stashLabels q split a i
  let code := pub.encode (q i)
  let gate := ArithmeticWire.dealerReal tags (c.slots i).tags (C i) code (c.slots i).query
    (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block) (y i) (c.slots i).word (c.slots i).maskedReply
  let head := (v.2 i).2.2.2
  let coins := (head.client.map ShareClientView.coins).getD 0
  let aux := AppendixB.client .first g (disclose C q i) coins
  let msg := ArithmeticWire.dealerSim head.tagTriples head.appendTag (u.1.2 i).triple aux (u.2 i)
  have sel := DealerEpoch.output_value T W g stashLabels layout q split good c i
  change ArithmeticWire.wordValue (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block) (y i) = db (q i) at sel
  have last := congrArg ArithmeticWire.DealerView.client
    (ArithmeticWire.dealer_agrees tags (c.slots i).tags (C i) code (c.slots i).query
      (a.1.flagWord,a.2.flagWord) (a.1.block,a.2.block) (y i) (c.slots i).word (c.slots i).maskedReply)
  rw [sel] at last
  have maskEq : u.2 i = (Beaver.maskIso (ArithmeticWire.rawWord (a.1.flagWord,a.2.flagWord)
      (a.1.block,a.2.block) (y i) (c.slots i).word).1).toFun (c.slots i).maskedReply := rfl
  have msgEq : msg.client = gate.client := by
    cases h : C i
    · simpa only [gate,msg,aux,AppendixB.client,disclose,h,Bool.false_eq_true,↓reduceIte,
        Option.map_none,ArithmeticWire.dealerSim] using last
    · have hc : coins = (c.slots i).query := by
        simp only [coins,head,v,DealerEpoch.run,ArithmeticWire.dealerReal,h,↓reduceIte]
        rfl
      simpa only [gate,msg,aux,AppendixB.client,disclose,h,↓reduceIte,hc,maskEq,Option.map_some,
        ArithmeticWire.dealerSim] using last
  dsimp only [simulateWord,rawWord]
  dsimp only [u] at rowEq
  simp only [rowEq]
  exact Prod.ext rfl (Prod.ext (scanEq i) (Prod.ext rfl msgEq))

/-- One scalar dealer transcript plus its extra payloads jointly. The
data-layout and trace are common to every word and each corrupt client
receives all coordinates of the same addressed public block. -/
theorem dealer_normalizes (good : Function.Injective stashLabels) (words : Fin d → Fin n → Word w) :
    UniformEquivalent (raw T W pub dbLabels stashLabels layout q splits key C words)
      (fun t : DealerCoins T W m k × (Fin d → Tape n m w) =>
        extend T W pub words (disclose C q) t.2
          (DealerEpoch.normalized T W pub dbLabels stashLabels layout q key C t.1)) := by
  refine ⟨RawEpoch.fiber (DealerEpoch.coupling T W pub stashLabels layout q splits)
    (fun t => Iso.pi fun j => iso T W pub stashLabels layout q splits (words j) t),?_⟩
  intro t
  dsimp only [RawEpoch.fiber,Iso.pi,extend,raw]
  rw [DealerEpoch.raw_dealer_agrees T W pub dbLabels stashLabels layout q splits key C good]
  exact congrArg (_ , ·) (funext fun j =>
    word_agrees T W pub dbLabels stashLabels layout q splits key C good (words j) t.1 (t.2 j))

end Shark.VectorDealer
