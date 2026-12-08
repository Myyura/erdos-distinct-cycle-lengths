module
public import DistinctCycleLengths.StructureOpeningAssembly
public import DistinctCycleLengths.StructureOpeningBills

/-! The natural-number rank and interface lists of each graph yield the
weighted inventories by multiplying each occurrence by its source mass.
Fibre bills use ordinary integer sums before that multiplication. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Exhaustion Stations
open scoped Classical Topology
noncomputable section
structure RankList where
  count : ℕ
  size : Fin count→ℕ
def RankList.select (s : RankList) (p : ℕ→Prop) := (univ.filter (fun a => p (s.size a))).card
def RankList.total (s : RankList) := ∑ a,s.size a

variable (F : Family) (s : Fin F.size → RankList)
def wholeInventory : RankInventory F := ⟨fun i => (s i).count,fun i => (s i).size⟩

theorem occurrence_sum (p : ℕ→Prop) :
    (wholeInventory F s).occurrences p = ∑ i,((s i).select p:ℝ)*(F.model.law i).real Set.univ := by
  unfold RankInventory.occurrences
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro i _
  change (∑ a : Fin (s i).count, if p ((s i).size a) then (F.model.law i).real Set.univ else 0) = _
  rw [← sum_filter]; simp [RankList.select]

theorem inventory_sum : (∑ a,(wholeInventory F s).mass a) = ∑ i,((s i).total:ℝ)*(F.model.law i).real Set.univ := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro i _
  change (∑ a : Fin (s i).count,((s i).size a:ℝ)*(F.model.law i).real Set.univ)=_
  simp [RankList.total,Nat.cast_sum,sum_mul]

namespace OpenAssembly
variable (g : ∀i,RowOpening (F.model.graph i)) (own : ∀ i,(g i).Entry → Fin (s i).count)

def originalOwner (a : (returnedInventory (assembled F g)).Label) : (wholeInventory F s).Label :=
  let t := entryEquiv F g a
  ⟨t.1,own t.1 t.2⟩

theorem owner_bill (i : Fin F.size) (b : Fin (s i).count) :
    (∑ a∈univ.filter (fun a => originalOwner F s g own a=⟨i,b⟩),(returnedInventory (assembled F g)).mass a) =
    ((∑ t∈univ.filter (fun t => own i t=b),(g i).entryValue t):ℕ)*(F.model.law i).real Set.univ := by
  let e := entryEquiv F g
  let f (x : (j : Fin F.size) × (g j).Entry) := if (⟨x.1,own x.1 x.2⟩ : (wholeInventory F s).Label)=⟨i,b⟩
    then ((g x.1).entryValue x.2:ℝ)*(F.model.law x.1).real Set.univ else 0
  rw [sum_filter]
  simp_rw [entry_mass F g]
  change (∑ a,f (e a)) = _
  rw [e.sum_comp f,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · change (∑ t : (g i).Entry, if (⟨i,own i t⟩ : (wholeInventory F s).Label)=⟨i,b⟩
      then ((g i).entryValue t:ℝ)*(F.model.law i).real Set.univ else 0) = _
    have same (t : (g i).Entry) : (⟨i,own i t⟩ : (wholeInventory F s).Label)=⟨i,b⟩ ↔ own i t=b := by
      exact ⟨fun eq => by cases eq; rfl,fun eq => by rw [eq]⟩
    simp [Nat.cast_sum,Finset.sum_mul,Finset.sum_filter,same]
  · intro j _ ne
    apply sum_eq_zero; intro t _
    exact ite_eq_right (fun eq => ne (congrArg Sigma.fst eq))
  · simp

end OpenAssembly
end
end DistinctCycleLengths.Structure
