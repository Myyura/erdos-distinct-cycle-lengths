module

public import DistinctCycleLengths.V2Packing
public import DistinctCycleLengths.CertificateDensity

/-! Finite tables of common dilations on arbitrary connected labelled graphs.
All input parameters, cycle endpoints, density heights and objectives of a row
are rational. Intervals are half open since endpoints have zero volume. -/
@[expose] public section
namespace DistinctCycleLengths.V2

open Finset MeasureTheory Set
open MetricFamily
open scoped Classical ENNReal
noncomputable section

structure RationalRow where
  m : ℕ
  n : ℕ
  G : Mesh.Edges m n
  connected : Mesh.connectedOn G univ univ = true
  a : Fin m → ℚ
  positive : ∀ e, 0 < a e
  u : ℚ
  v : ℚ
  u_nonneg : 0 ≤ u
  uv : u < v
  mass : ℚ
  mass_nonneg : 0 ≤ mass

namespace RationalRow

variable (r : RationalRow)

def length (C : Finset (Fin r.m)) : ℚ := ∑ e ∈ C, r.a e
def rank : ℚ := (r.m+1-r.n : ℕ) * r.mass
def cost : ℚ := r.mass * ((r.u+r.v)/2) * r.length univ
def height (C : Finset (Fin r.m)) : ℚ := r.mass / ((r.v-r.u)*r.length C)
def band (C : Finset (Fin r.m)) : Set ℝ :=
  Ico (↑(r.u*r.length C) : ℝ) (↑(r.v*r.length C) : ℝ)
def density (C : Finset (Fin r.m)) : ℝ → ℝ≥0∞ :=
  (r.band C).indicator (fun _ => ENNReal.ofReal (r.height C))
def metric (z : ℝ) : Fin r.m → ℝ := fun e => (r.a e : ℝ)*z
def law : Measure (Fin r.m → ℝ) :=
  ENNReal.ofReal (↑(r.mass/(r.v-r.u)) : ℝ) •
    (volume.restrict (Ico (r.u:ℝ) r.v)).map r.metric

theorem measurable_metric : Measurable r.metric :=
  Measurable.of_eval fun _ => measurable_const.mul measurable_id

theorem length_metric (C : Finset (Fin r.m)) (z : ℝ) :
    lengthOn C (r.metric z) = (r.length C : ℝ)*z := by
  simp [lengthOn,metric,length,Finset.sum_mul]

theorem measurable_density (C : Finset (Fin r.m)) : Measurable (r.density C) :=
  measurable_const.indicator measurableSet_Ico

private theorem height_nonneg (C : Finset (Fin r.m)) : 0 ≤ r.height C := by
  unfold height length
  exact div_nonneg r.mass_nonneg (mul_nonneg (sub_nonneg.mpr r.uv.le)
    (sum_nonneg fun e _ => (r.positive e).le))

private theorem weight_nonneg : 0 ≤ (r.mass/(r.v-r.u):ℚ) :=
  div_nonneg r.mass_nonneg (sub_nonneg.mpr r.uv.le)

theorem law_mass : r.law.real univ = (r.mass:ℝ) := by
  have hw : 0 ≤ (↑(r.mass/(r.v-r.u)) : ℝ) := by exact_mod_cast r.weight_nonneg
  have hd : (0:ℝ) < (r.v:ℝ)-r.u := by exact_mod_cast sub_pos.mpr r.uv
  rw [Rat.cast_div, Rat.cast_sub] at hw
  simp only [law,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw,Measure.map_apply r.measurable_metric MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Real.volume_Ico,ENNReal.toReal_ofReal hd.le,
    Rat.cast_div,Rat.cast_sub]
  field_simp

theorem admissible : IsFiniteMeasure r.law ∧ (∀ᵐ x ∂r.law, ∀ e, 0 < x e) ∧
    Integrable (lengthOn univ) r.law := by
  have : IsFiniteMeasure ((volume:Measure ℝ).restrict (Ico (r.u:ℝ) r.v)) :=
    ⟨by simp [Real.volume_Ico]⟩
  let := Measure.isFiniteMeasure_map ((volume:Measure ℝ).restrict (Ico (r.u:ℝ) r.v)) r.metric
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top,?_,?_⟩
  · apply Measure.ae_smul_measure
    apply (ae_map_iff r.measurable_metric.aemeasurable ?_).mpr
    · have mem := ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ico (a := (r.u:ℝ)) (b := (r.v:ℝ)))
      have nz := ((volume:Measure ℝ).restrict (Ico (r.u:ℝ) r.v)).ae_ne 0
      filter_upwards [mem,nz] with z hz hz0 e
      exact mul_pos (by exact_mod_cast r.positive e)
        (lt_of_le_of_ne ((show (0:ℝ) ≤ r.u by exact_mod_cast r.u_nonneg).trans hz.1) hz0.symm)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (measurable_pi_apply e)
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable
      r.measurable_metric.aemeasurable).mpr
    simp only [Function.comp_def,length_metric]
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le (μ := (volume:Measure ℝ))
      (show (r.u:ℝ) ≤ r.v by exact_mod_cast r.uv.le)).mp ((continuous_const.mul continuous_id).intervalIntegrable ..)

theorem law_cost : (∫ x, lengthOn univ x ∂r.law) = (r.cost:ℝ) := by
  have hw : 0 ≤ (↑(r.mass/(r.v-r.u)) : ℝ) := by exact_mod_cast r.weight_nonneg
  have hd : (0:ℝ) < (r.v:ℝ)-r.u := by exact_mod_cast sub_pos.mpr r.uv
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal hw,smul_eq_mul,
    integral_map r.measurable_metric.aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [length_metric]
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (sub_pos.mp hd).le,
    intervalIntegral.integral_const_mul,integral_id]
  simp only [cost,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
  field_simp
  ring

/-- The full pushforward of one cycle's length law, including its exact
constant Radon--Nikodym density and its rational support endpoints. -/
theorem law_cycle (C : Finset (Fin r.m)) (hC : C.Nonempty) :
    r.law.map (lengthOn C) = volume.withDensity (r.density C) := by
  have hs : 0 < r.length C := sum_pos (fun e _ => r.positive e) hC
  have hs' : (0:ℝ) < r.length C := by exact_mod_cast hs
  rw [law,Measure.map_smul _ (measurable_lengthOn _).aemeasurable,
    Measure.map_map (measurable_lengthOn _) r.measurable_metric]
  have eq : lengthOn C ∘ r.metric = ((r.length C : ℝ)*·) := funext (r.length_metric C)
  rw [eq,Certificate.pushforward_interval _ _ _ hs',smul_smul,density,band,withDensity_indicator measurableSet_Ico,
    withDensity_const]
  congr 1
  · rw [← ENNReal.ofReal_mul (by exact_mod_cast r.weight_nonneg)]
    simp only [height,Rat.cast_div,Rat.cast_sub,Rat.cast_mul]
    congr 1
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  · congr 1
    simp only [Rat.cast_mul,mul_comm]

end RationalRow

def tableFamily {I : Type} (rows : I → RationalRow) : MetricFamily I where
  edges i := (rows i).m
  vertices i := (rows i).n
  graph i := (rows i).G
  law i := (rows i).law

theorem table_achieves {I : Type} [Fintype I] (rows : I → RationalRow)
    (cap : (tableFamily rows).cycleMeasure ≤ volume) :
    PackingAchieves (↑(∑ i, (rows i).rank) : ℝ) (↑(∑ i, (rows i).cost) : ℝ) := by
  have adm : (tableFamily rows).Admissible := fun i =>
    ⟨(rows i).admissible.1,(rows i).connected,(rows i).admissible.2⟩
  convert finite_packing_achieves (tableFamily rows) adm cap using 1
  · push_cast
    apply sum_congr rfl
    intro i _
    change (↑((rows i).rank) : ℝ) = _ * (rows i).law.real univ
    rw [(rows i).law_mass]
    simp [RationalRow.rank,tableFamily]
  · push_cast
    exact sum_congr rfl fun i _ => (rows i).law_cost.symm

end
end DistinctCycleLengths.V2
