module
public import DistinctCycleLengths.PaperMeshTheorem

/-! The station-rank and affordable-background tails for an arbitrary
index set of graph types. Finite restrictions use the same graph,
decoration, and Borel law at every retained index. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Poisson Mesh.Cutoff MeasureTheory MetricFamily Exhaustion Filter
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} (F : MetricFamily I) (D : Decoration F)
def stationTerm (h : ℕ) (i : I) : ℝ := ((D.row i).rankTail h:ℝ)*(F.law i).real Set.univ
def backgroundTerm (h : ℕ) (i : I) := (D.row i).backgroundCost h (F.law i)

theorem station_term_le (h : ℕ) (i : I) : 0≤stationTerm F D h i ∧ stationTerm F D h i≤typeRank F i := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) measureReal_nonneg⟩
  cases D.row i with
  | background => exact Nat.zero_le _
  | stations row =>
    by_cases non : 1≤row.stationCount
    · exact (sum_le_sum (fun j _ => show (if h<row.stationRank j then row.stationRank j else 0)≤row.stationRank j by split <;> omega)).trans
        ((Nat.le_add_right _ _).trans_eq (row.rank_eq non).symm)
    · have z : row.stationCount=0 := by omega
      have : IsEmpty (Fin row.stationCount) := z ▸ inferInstance
      simp [Row.rankTail]

theorem background_term_le (adm : F.Admissible) (h : ℕ) (i : I) :
    0≤backgroundTerm F D h i ∧ backgroundTerm F D h i≤typeCost F i := by
  have pos : ∀ᵐ x ∂F.law i,0≤lengthOn univ x := (adm i).2.2.1.mono fun _ hw => sum_nonneg (fun e _ => (hw e).le)
  have total := integral_nonneg_of_ae pos
  unfold backgroundTerm
  cases D.row i with
  | stations => exact ⟨le_rfl,total⟩
  | background =>
    by_cases big : h<(cycles (F.graph i)).card <;> simp only [Row.backgroundCost,big,ite_true,ite_false]
    · exact ⟨integral_nonneg_of_ae (ae_mono Measure.restrict_le_self pos),
        integral_mono_measure Measure.restrict_le_self pos (adm i).2.2.2⟩
    · exact ⟨le_rfl,total⟩

def finiteDecorated (adm : F.Admissible) (s : Finset I) : Decorated where
  carrier := Family.ofFamily (finitePart F s) (fun i => adm i.val)
  data := (show Decoration (finitePart F s) from ⟨fun i => D.row i.val⟩).reindex (Fintype.equivFin ↥s).symm

theorem finite_tails (adm : F.Admissible) (s : Finset I) (h : ℕ)
    (r : Summable (typeRank F)) (m : Summable (typeCost F)) :
    (finiteDecorated F D adm s).data.stationTail h≤ ∑' i,stationTerm F D h i ∧
    (finiteDecorated F D adm s).data.backgroundTail h≤ ∑' i,backgroundTerm F D h i := by
  let d : Decoration (finitePart F s) := ⟨fun i => D.row i.val⟩
  let e := (Fintype.equivFin ↥s).symm
  obtain ⟨st,bg⟩ := d.reindex_tails e h
  change (d.reindex e).stationTail h≤_ ∧ (d.reindex e).backgroundTail h≤_
  rw [st,bg]
  change (∑ i : ↥s,stationTerm F D h i.val)≤_ ∧ (∑ i : ↥s,backgroundTerm F D h i.val)≤_
  rw [sum_coe_sort,sum_coe_sort]
  have a := station_term_le F D h
  have b := background_term_le F D adm h
  exact ⟨sum_le_hasSum _ (fun i _ => (a i).1) ((Summable.of_nonneg_of_le (fun i => (a i).1) (fun i => (a i).2) r).hasSum),
    sum_le_hasSum _ (fun i _ => (b i).1) ((Summable.of_nonneg_of_le (fun i => (b i).1) (fun i => (b i).2) m).hasSum)⟩

end DistinctCycleLengths.Stations
