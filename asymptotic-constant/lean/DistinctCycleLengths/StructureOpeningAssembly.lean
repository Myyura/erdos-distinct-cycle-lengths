module
public import DistinctCycleLengths.StructureRowLaws
public import DistinctCycleLengths.StationRowAssembly

/-! Disjoint union and reindexing of row openings. Every returned rank
label remembers its original input row, its output component and its
station or background-block index in that component. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Exhaustion Stations
open scoped Classical Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace RowOpening
variable {m n : ℕ} {G : Edges m n} (s : RowOpening G)
abbrev Entry := (j : Fin s.rows) × Fin (rowEntries (s.decoration j)).1
def entryValue (a : s.Entry) := (rowEntries (s.decoration a.1)).2 a.2
def rowRank := ∑ j,(s.edges j+1-s.verts j)
end RowOpening

namespace OpenAssembly
variable (F : Family) (s : ∀ i,RowOpening (F.model.graph i))
def component (i : Fin F.size) : Decorated :=
  let := (F.adm i).1
  (s i).asDecorated (F.model.law i) (F.adm i).2.2.1 (F.adm i).2.2.2
def assembled : Decorated where
  carrier := PacketFamilies.gather (fun i => (component F s i).carrier)
  data := ⟨fun i =>
    let a := (Fintype.equivFin ((i : Fin F.size) × Fin (s i).rows)).symm i
    (s a.1).decoration a.2⟩

def entryEquiv : (returnedInventory (assembled F s)).Label ≃ ((i : Fin F.size) × (s i).Entry) :=
  (Equiv.sigmaCongrLeft (β:=fun a : (i : Fin F.size) × Fin (s i).rows =>
    Fin (rowEntries ((s a.1).decoration a.2)).1) (Fintype.equivFin _).symm).trans
      (Equiv.sigmaAssoc (fun i j => Fin (rowEntries ((s i).decoration j)).1))

theorem entry_value (a : (returnedInventory (assembled F s)).Label) :
    let t := entryEquiv F s a
    (returnedInventory (assembled F s)).size a=(s t.1).entryValue t.2 := rfl

theorem entry_mass (a : (returnedInventory (assembled F s)).Label) :
    let t := entryEquiv F s a
    (returnedInventory (assembled F s)).mass a=((s t.1).entryValue t.2:ℝ)*(F.model.law t.1).real Set.univ := by
  let t := entryEquiv F s a
  change _*((F.model.law t.1).map ((s t.1).lengths t.2.1)).real Set.univ = _
  simp only [measureReal_def,Measure.map_apply ((s _).measurable_lengths _) MeasurableSet.univ,Set.preimage_univ]
  rfl

theorem bills : (assembled F s).carrier.rank=∑ i,((s i).rowRank:ℝ)*(F.model.law i).real Set.univ ∧
    (assembled F s).carrier.cost≤F.cost ∧ (assembled F s).carrier.cycles≤F.cycles := by
  have h := PacketFamilies.totals (fun i => (component F s i).carrier)
  refine ⟨h.1.trans ?_,h.2.1.le.trans ?_,h.2.2.1.le.trans ?_⟩
  · apply sum_congr rfl; intro i _
    let := (F.adm i).1
    have eq := (s i).rank_eq (F.model.law i) (F.adm i).2.2.1 (F.adm i).2.2.2
    simp only [RowOpening.rowRank,Nat.cast_sum]; exact eq
  · apply sum_le_sum; intro i _
    let := (F.adm i).1
    exact (s i).cost_le (F.model.law i) (F.adm i).2.2.1 (F.adm i).2.2.2
  · apply sum_le_sum; intro i _
    let := (F.adm i).1
    exact (s i).cycle_le (F.model.law i) (F.adm i).2.2.1 (F.adm i).2.2.2

end OpenAssembly
end
end DistinctCycleLengths.Structure
