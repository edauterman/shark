import Shark.ShapeGates
import Shark.IndexGates

/-! # Local costs still required by the NAND reduction

The layout and the structural operations of the typed catalogue are derived
here. The remaining computational contracts concern specific functions of a
single protocol model. All may use the same polynomial upper bound `v 0`. -/
namespace Shark.Protocol
open Nand Circuits EndToEnd

def Model.layoutFor (M : Model) : BitLayout := BitLayout.interval M.n M.m

abbrev Model.nand (M : Model) := M.layoutFor.basis

/-- The address and payload bounds allow linear-size multiplexers and option
    operations. The bounds can be enlarged freely when pricing the gates. -/
structure Operations (M : Model) (v : Nat → Nat) : Prop where
  dimM : M.m ≤ v 1
  dimN : M.n ≤ v 2
  dimD : M.d ≤ v 3
  addresses : (M.n + M.m + 2) * 4 ≤ v 0
  payloads : (4 * M.k + 3 * M.w + 1) * 4 ≤ v 0
  tag : TagOps M.nand v M.p
  word : WordOps M.nand v M.w
  index : WordOps M.nand v M.k
  label : EqOps M.nand v M.G
  labelMux : MuxOps M.nand v M.G
  port : PortOps M.nand v M.k M.w
  visible : ∀ ks, VisibleOps M.nand v M.k (pack (M.params ks))
  labelMap : LabelOps M.nand v M.store.label
  tagScheme : SchemeOps M.nand v M.tagDPF
  wordScheme : SchemeOps M.nand v M.wordDPF
  prf : ∀ ks, PrfOps M.nand v (M.params ks)
  expand : ∀ ks, ExpandOps M.nand v (M.params ks)

/-- In particular, no premise ranges over wiring for arbitrary Lean types. -/
theorem Operations.catalogue {M : Model} {v : Nat → Nat} (ops : Operations M v) :
    Catalogue M.nand v M := by
  let L := M.layoutFor
  have hn : M.n ≤ L.maxIndex := Nat.le_add_right _ _
  have hm : M.m ≤ L.maxIndex := Nat.le_add_left _ _
  have ha := ops.addresses
  have hp := ops.payloads
  have h : 1 ≤ v 0 := by omega
  exact ⟨fun ks =>
    ⟨ops.tag, ops.word, ops.label, L.boolOps (by omega), ops.labelMux,
     L.wordMux (w := M.w) h (by omega), L.addrMux hn hm ha, ops.port, ops.visible ks, ops.labelMap,
     L.addrOps h hn hm, L.laneOps h M.tagDPF M.wordDPF, L.wireOps h,
     ops.tagScheme, ops.wordScheme, L.dpfWiring h M.tagDPF M.wordDPF, L.wiring h,
     ⟨ops.dimM⟩, ⟨ops.dimN⟩, ⟨ops.dimD⟩⟩,
    fun ks => ⟨L.tapeReads h (M.params ks), ops.index, ops.prf ks, L.simWiring h⟩,
    fun ks =>
    ⟨L.indexOptionOps (n := M.n) (L.oneHotOption hn) (L.oneHot hn) (by omega),
     L.optionClient (k := M.k) (w := M.w) (by omega), L.optionView (k := M.k) (w := M.w) (by omega), L.optionShare (k := M.k) (by omega),
     L.indexOps (L.oneHot hn) h, L.wordMux (w := M.k) h (by omega), ops.expand ks,
     L.uniformReads h (M.params ks)⟩,
    L.outputGates h M⟩

end Shark.Protocol
