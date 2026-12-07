module
public import DistinctCycleLengths.V2K14TetraData

/-! All 44 prescribed-marginal tetrahedron rows as one actual graph family. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Tetra
open Certificate Finset Set MeasureTheory MetricFamily
open scoped ENNReal Classical
noncomputable section

theorem count : rows.length = 44 := by decide

private theorem rowValid (r : Row) (h : r ∈ rows) : r.valid = true :=
  List.all_eq_true.mp (by simp [rows,valid0,valid1,valid2,valid3,valid4,valid5] : rows.all Row.valid = true) r h

private theorem rowMarginals (r : Row) (h : r ∈ rows) : r.marginals = true := by
  have ok := rowValid r h
  simp only [Row.valid, Bool.and_eq_true] at ok
  exact ok.1.1.1.1

private theorem rowCostMatches (r : Row) (h : r ∈ rows) : r.cost = r.prescribedCost := by
  have ok : rows.all (fun t => decide (t.cost = t.prescribedCost)) = true := by
    simp [rows,cost0,cost1,cost2,cost3,cost4,cost5]
  exact of_decide_eq_true (List.all_eq_true.mp ok r h)

def packing : MetricFamily (Fin rows.length) where
  edges _ := 6
  vertices _ := 4
  graph _ := graph
  law i := rows[i].law

theorem packing_admissible : packing.Admissible := by
  intro i
  obtain ⟨fin,pos,cost⟩ := admissible rows[i] (rowValid _ (List.getElem_mem ..))
  exact ⟨fin, template_connected Shape.tetrahedron, pos, cost⟩

theorem packing_marginals (i : Fin rows.length) (k : Fin 7) :
    (packing.law i).map (lengthOn (cycleAt k)) = Mixture.band rows[i].mass rows[i].lo[k] rows[i].hi[k] :=
  prescribed_marginal _ (rowMarginals rows[i] (List.getElem_mem ..)) k

theorem packing_cycle_measure : packing.cycleMeasure =
    ∑ i : Fin rows.length, ∑ k : Fin 7, Mixture.band rows[i].mass rows[i].lo[k] rows[i].hi[k] := by
  change (∑ i : Fin rows.length, ∑ s ∈ Mesh.cycles graph, rows[i].law.map (lengthOn s)) = _
  apply sum_congr rfl
  intro i _
  have nodup : (List.ofFn cycleAt).Nodup := by decide
  rw [← all_cycles, List.sum_toFinset _ nodup, List.map_ofFn, List.sum_ofFn]
  exact sum_congr rfl (fun k _ => packing_marginals i k)

theorem packing_cost : packing.integratedCost = ∑ i : Fin rows.length, tick*rows[i].prescribedCost := by
  change (∑ i : Fin rows.length, ∫ x, lengthOn univ x ∂rows[i].law) = _
  apply sum_congr rfl
  intro i _
  rw [mean_cost rows[i] (rowValid rows[i] (List.getElem_mem ..)), rowCostMatches rows[i] (List.getElem_mem ..)]

theorem packing_rank : packing.integratedRank = ∑ i : Fin rows.length, 3*(rows[i].mass:ℝ) := by
  change (∑ i : Fin rows.length, (3:ℝ)*rows[i].law.real Set.univ) = _
  apply sum_congr rfl
  intro i _
  have ok := rowValid rows[i] (List.getElem_mem ..)
  rw [measureReal_def, law_mass _ ok, ENNReal.toReal_ofReal]
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact_mod_cast ok.2.1.le

end
end DistinctCycleLengths.V2K14.Tetra
