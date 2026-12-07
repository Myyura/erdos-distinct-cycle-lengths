module
public import DistinctCycleLengths.V2K14SphereLaw
public import DistinctCycleLengths.V2K14SphereRow

/-! The full Borel distribution of the spherical component of a physical
cycle. The radius is the norm of the sum of its actual edge vectors. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset Set MeasureTheory MetricFamily
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section

namespace Sphere
def densityThree (_ : ℝ) : ℝ := 1/2
def densityFive (x : ℝ) : ℝ := 3*(1-x^2)/4

private theorem identify (d : ℕ) (q : ℝ → ℝ) (c : Continuous q) (ev : ∀ x,q (-x) = q x)
    (nn : ∀ x ∈ Ioo (-1:ℝ) 1, 0 ≤ q x) (one : (∫ x in (-1:ℝ)..1,q x) = 1)
    (tail : ∀ t, 0 < t → t < 1 → (axisLaw d).real (Ioi t) = ∫ x in t..1,q x) :
    axisLaw d = densityLaw q := by
  let _ : IsProbabilityMeasure (densityLaw q) :=
    ⟨by rw [density_full,density_interval c nn (by norm_num) Subset.rfl,one,ENNReal.ofReal_one]⟩
  apply symmetric_tail_ext _ _ (axis_symmetric _) (density_symmetric c ev)
  intro t ht
  rw [density_tail ht]
  by_cases ho : t < 1
  · rw [density_interval c nn ho.le (by intro x hx; exact ⟨by linarith only [ht,hx.1],hx.2⟩),← tail t ht ho]
    exact (ofReal_measureReal (μ := axisLaw d) (s := Ioi t) (by finiteness)).symm
  · rw [axis_above _ (le_of_not_gt ho),Set.Ioo_eq_empty ho,measure_empty]

theorem axis_density_three : axisLaw 2 = densityLaw densityThree := by
  have val (a b : ℝ) : (∫ x in a..b, densityThree x) = (b-a)/2 := by
    simp [densityThree,div_eq_mul_inv]
  apply identify 2 densityThree continuous_const (fun _ => rfl) (fun _ _ => by norm_num [densityThree])
  · rw [val]
    norm_num
  · intro t ht ho
    rw [val]
    exact axis_tail_three ht ho

theorem axis_density_five : axisLaw 4 = densityLaw densityFive := by
  have val (a b : ℝ) : (∫ x in a..b, densityFive x) = (3*b-b^3-3*a+a^3)/4 := by
    have f (x : ℝ) : densityFive x = (3/4)*(1-x^2) := by unfold densityFive; ring
    simp_rw [f]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x^2)
      (continuous_const.intervalIntegrable ..) ((continuous_id.pow 2).intervalIntegrable ..),
      intervalIntegral.integral_const,integral_pow]
    push_cast
    simp only [smul_eq_mul,mul_one]
    ring
  apply identify 4 densityFive (by unfold densityFive; fun_prop) (by simp [densityFive]) (by
    intro x hx
    unfold densityFive
    nlinarith only [mul_pos (sub_pos.mpr hx.2) (by linarith only [hx.1] : 0 < 1+x)])
  · rw [val]
    norm_num
  · intro t ht ho
    rw [val]
    rw [axisLaw,axis_tail_five ht ho]
    ring

theorem radial_law {d} (v : E (d+1)) : (reference (d+1)).map (projection v) =
    (axisLaw d).map (fun z : ℝ => ‖v‖*z) := by
  have same : ‖v‖ = ‖‖v‖ • axis d‖ := by rw [norm_smul]; simp [axis]
  rw [same_norm_law same,axisLaw,Measure.map_map (g := fun z : ℝ => ‖v‖*z) (measurable_const.mul measurable_id) (measurable_projection _)]
  congr 1
  funext x
  simp [projection,real_inner_smul_left]

end Sphere

namespace SphereRow
open Sphere

def cycleImage (r : SphereRow) (C : Finset (Fin r.base.edges)) (q : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal r.base.weight • (densityLaw q).map (fun z : ℝ =>
    r.factor*((∑ e ∈ C,r.center e)+‖∑ e ∈ C,r.vector e‖*z))

theorem cycleLaw_of_axis (r : SphereRow) {d} (dim : r.dim = d+1) {q : ℝ → ℝ}
    (profile : axisLaw d = densityLaw q) (C : Finset (Fin r.base.edges)) :
    r.law.map (lengthOn C) = r.cycleImage C q := by
  obtain ⟨base,n,sh⟩ := r
  dsimp only at dim
  subst n
  let r : SphereRow := ⟨base,d+1,sh⟩
  change r.law.map (lengthOn C) = r.cycleImage C q
  let f := fun z : ℝ => r.factor*((∑ e ∈ C,r.center e)+z)
  have fm : Measurable f := measurable_const.mul (measurable_const.add measurable_id)
  let v := ∑ e ∈ C,r.vector e
  have comp : lengthOn C ∘ r.metric = f ∘ projection v := funext (r.length_metric C)
  rw [law,Measure.map_smul _ (measurable_lengthOn _).aemeasurable,
    Measure.map_map (measurable_lengthOn _) r.measurable_metric,comp,
    ← Measure.map_map fm (measurable_projection _),radial_law (d := d),profile,
    Measure.map_map (f := fun z : ℝ => ‖v‖*z) fm (measurable_const.mul measurable_id)]
  rfl

theorem cycle_density_three (r : SphereRow) (dim : r.dim = 3) (C : Finset (Fin r.base.edges)) :
    r.law.map (lengthOn C) = r.cycleImage C densityThree :=
  r.cycleLaw_of_axis (d := 2) dim axis_density_three C

theorem cycle_density_five (r : SphereRow) (dim : r.dim = 5) (C : Finset (Fin r.base.edges)) :
    r.law.map (lengthOn C) = r.cycleImage C densityFive :=
  r.cycleLaw_of_axis (d := 4) dim axis_density_five C

end SphereRow
end
end DistinctCycleLengths.V2K14Fixed
