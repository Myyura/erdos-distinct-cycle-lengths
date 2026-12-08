module
public import DistinctCycleLengths.V2K14TiltedMarginal
public import DistinctCycleLengths.V2K14ProductRadii
public import DistinctCycleLengths.V2K14ProductBox

/-! The unique tilted law in the fixed packing has an explicit Borel
marginal on every physical cycle, with nonzero radius. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.TiltedRow
open Set MeasureTheory MetricFamily Finset Sphere
open scoped ENNReal
noncomputable section

def velocity (r : TiltedRow) (C : Finset (Fin r.base.edges)) : Sphere.E 3 := ∑ e ∈ C,r.sphere.vector e

def shifted (r : TiltedRow) (C : Finset (Fin r.base.edges)) (z : ℝ) : ℝ :=
  r.sphere.factor * ((∑ e ∈ C,r.sphere.center e)+z)

def weightOn (r : TiltedRow) (C : Finset (Fin r.base.edges)) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1+tiltSlope r.b (velocity r C)*y)

theorem cycle (r : TiltedRow) (valid : r.valid) (C : Finset (Fin r.base.edges)) :
    r.law.map (lengthOn C) = ENNReal.ofReal r.base.weight •
      (((ProductRow.band ‖velocity r C‖).withDensity (weightOn r C)).map (shifted r C)) := by
  have measurable : Measurable (shifted r C) :=
    measurable_const.mul (measurable_const.add measurable_id)
  have eq : lengthOn C ∘ r.sphere.metric = shifted r C ∘ projection (velocity r C) :=
    funext (r.sphere.length_metric C)
  rw [law,Measure.map_smul _ (measurable_lengthOn C).aemeasurable,
    Measure.map_map (measurable_lengthOn C) r.sphere.measurable_metric,eq,
    ← Measure.map_map measurable (measurable_projection _),projected_tilt _ _ (r.bound valid)]
  rfl

theorem fixed_cycle (C : Finset (Fin tiltedRow.base.edges)) (hc : C ∈ Mesh.cycles tiltedRow.base.graph) :
    let ρ := ‖velocity tiltedRow C‖
    0 < ρ ∧ tiltedRow.law.map (lengthOn C) = ENNReal.ofReal tiltedRow.base.weight •
      (((ProductRow.bandUpper ρ ρ).withDensity (weightOn tiltedRow C)).map (shifted tiltedRow C)) := by
  intro ρ
  have square := ProductRow.Data.tilted_nonzero C hc
  have info := tiltedRow.sphere.shiftSquare_eq C
  have positives : 0 < (tiltedRow.sphere.shiftSquare C:ℝ) := by exact_mod_cast square
  have pos : 0 < ρ := by
    change (tiltedRow.sphere.shiftSquare C:ℝ) = ρ^2 at info
    nlinarith only [info,positives,norm_nonneg (velocity tiltedRow C)]
  refine ⟨pos,?_⟩
  rw [cycle tiltedRow tilted_valid C,ProductRow.band_nonzero ρ pos.ne',abs_of_pos pos]

end
end DistinctCycleLengths.V2K14Fixed.TiltedRow
