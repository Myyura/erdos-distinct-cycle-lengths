module
public import DistinctCycleLengths.MetricFamilies
public import DistinctCycleLengths.Limit
public import DistinctCycleLengths.MeshEarCount

/-! Section 5.1: scaling both mass and edge lengths optimizes the quadratic
profit. The remaining inputs in these reductions are the packing and
discretization inequalities from Sections 2 and 3. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter MeasureTheory Finset
open scoped Topology

def MetricProfitBound : Prop :=
  ∀ {h : ℕ} (F : MetricFamily (Fin h)), F.Admissible → F.cycleMeasure ≤ volume →
    2*F.integratedRank - F.integratedCost ≤ sharpCoefficient^2

def MetricPackingBound : Prop :=
  ∀ {h : ℕ} (F : MetricFamily (Fin h)), F.Admissible → F.cycleMeasure ≤ volume →
    0 < F.integratedCost → F.integratedRank^2/F.integratedCost ≤ sharpCoefficient^2

theorem metricPacking_of_profit (hp : MetricProfitBound) : MetricPackingBound := by
  intro h F hadm hcap hcost
  let R := F.integratedRank
  let M := F.integratedCost
  change 0 < M at hcost
  change R^2/M ≤ _
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  rcases hR.eq_or_lt with hz | hr
  · rw [← hz,zero_pow (by decide),zero_div]
    exact sq_nonneg _
  have hs : 0 < R/M := div_pos hr hcost
  have bound := hp (F.dilate (R/M)) (F.dilate_admissible hs hadm) (F.dilate_capacity hs hcap)
  rw [F.dilate_rank hs,F.dilate_cost hs] at bound
  change 2*(R/M*R)-(R/M)^2*M ≤ _ at bound
  convert bound using 1
  field_simp
  ring

theorem metricProfit_of_mesh_approximation
    (rounding : ∀ {h : ℕ} (F : MetricFamily (Fin h)), F.Admissible → F.cycleMeasure ≤ volume →
      ∀ᶠ k : ℕ in atTop, 2*F.integratedRank-F.integratedCost-2/k ≤ Mesh.meshValue k)
    (packing : ∀ᶠ k : ℕ in atTop, Mesh.meshValue k ≤ sharpCoefficient^2) : MetricProfitBound := by
  intro h F hadm hcap
  have small : Tendsto (fun k : ℕ => (2:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (f := fun k : ℕ => 2*F.integratedRank-F.integratedCost-2/k)
    (g := fun _ => sharpCoefficient^2) (by simpa only [sub_zero] using tendsto_const_nhds.sub small)
    tendsto_const_nhds
  filter_upwards [rounding F hadm hcap, packing] with _ hr hp using hr.trans hp

theorem meshGap_lower_of_packing {k : ℕ} (hk : 0 < k)
    (packing : Mesh.meshValue (4*k) ≤ sharpCoefficient^2) :
    1/(2*(k:ℝ))-1/(16*(k:ℝ)^2) ≤ sharpCoefficient^2-Mesh.meshValue k := by
  have h := Mesh.EarCount.fourfold_refinement hk
  linarith

end DistinctCycleLengths
