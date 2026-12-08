module
public import DistinctCycleLengths.V2K14Sphere
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Rotational invariance of the normalized ball and the exact covariance
of two projections of its radial direction in dimension three. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Finset MeasureTheory Set MetricFamily
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section

theorem rotate_reference {d} (R : E d ≃ₗᵢ[ℝ] E d) : MeasurePreserving R (reference d) (reference d) := by
  have pre : R ⁻¹' ball d = ball d := by ext x; simp [ball,Metric.mem_ball,dist_zero_right]
  have restricted := R.measurePreserving.restrict_preimage (s := ball d) Metric.isOpen_ball.measurableSet
  rw [pre] at restricted
  refine ⟨R.continuous.measurable,?_⟩
  rw [reference,Measure.map_smul _ R.continuous.measurable.aemeasurable,restricted.map_eq]

theorem projection_rotate {d} (R : E d ≃ₗᵢ[ℝ] E d) (v x : E d) :
    projection (R v) (R x) = projection v x := by
  have equivariant : direction (R x) = R (direction x) := by simp [direction]
  rw [projection,equivariant,R.inner_map_map]
  rfl

theorem same_norm_law {d} {u v : E d} (same : ‖u‖ = ‖v‖) :
    (reference d).map (projection u) = (reference d).map (projection v) := by
  let R := (ℝ ∙ (u-v))ᗮ.reflection
  have uv : R u = v := Submodule.reflection_sub same
  have compose : projection v ∘ R = projection u := by
    funext x
    rw [Function.comp_apply,← uv,projection_rotate]
  calc
    (reference d).map (projection u) = (reference d).map (projection v ∘ R) := by rw [compose]
    _ = ((reference d).map R).map (projection v) :=
      (Measure.map_map (measurable_projection _) R.continuous.measurable).symm
    _ = _ := by rw [(rotate_reference R).map_eq]

def second {d} (v : E d) := ∫ x, (projection v x)^2 ∂reference d

theorem same_norm_second {d} {u v : E d} (same : ‖u‖ = ‖v‖) : second u = second v := by
  have changeLaw (w : E d) : second w = ∫ t, t^2 ∂(reference d).map (projection w) := by
    rw [integral_map (measurable_projection w).aemeasurable (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t^2) _)]
    rfl
  rw [changeLaw u,changeLaw v,same_norm_law same]

theorem product_integrable {d} (u v : E d) : Integrable (fun x => projection u x * projection v x) (reference d) :=
  Integrable.mono' (integrable_const (‖u‖*‖v‖)) ((measurable_projection u).mul (measurable_projection v)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul (projection_bound u x) (projection_bound v x) (norm_nonneg _) (norm_nonneg _))

theorem square_integrable {d} (u : E d) : Integrable (fun x => (projection u x)^2) (reference d) := by
  simpa only [sq] using product_integrable u u

theorem axis_second (i : Fin 3) : second (EuclideanSpace.single i (1:ℝ)) = 1/3 := by
  have full : ∀ᵐ x ∂reference 3, (∑ j : Fin 3, (projection (EuclideanSpace.single j (1:ℝ)) x)^2) = 1 := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    have nonzero : ∀ᵐ (x : E 3) ∂volume, x ≠ 0 := by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (0 : E 3)).ae_notMem (volume : Measure (E 3))
    filter_upwards [nonzero] with x hx
    have unit : ‖direction x‖ = 1 := by
      rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    simpa only [projection,EuclideanSpace.inner_single_left,map_one,one_mul] using
      (EuclideanSpace.real_norm_sq_eq (direction x)).symm.trans (by rw [unit,one_pow])
  have sum_eq := integral_congr_ae full
  rw [integral_finsetSum _ (fun j _ => square_integrable _),integral_const,probReal_univ,one_smul] at sum_eq
  change (∑ j : Fin 3, second (EuclideanSpace.single j (1:ℝ))) = 1 at sum_eq
  have eq (j : Fin 3) : second (EuclideanSpace.single j (1:ℝ)) = second (EuclideanSpace.single i (1:ℝ)) :=
    same_norm_second (by simp)
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum_eq
  linarith

theorem second_moment (v : E 3) : second v = ‖v‖^2/3 := by
  let e := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have equal := same_norm_second (u := v) (v := ‖v‖ • e) (by rw [norm_smul]; simp [e])
  rw [equal]
  have scale : (fun x => (projection (‖v‖ • e) x)^2) = fun x => ‖v‖^2 * (projection e x)^2 := by
    funext x
    simp [projection,real_inner_smul_left,mul_pow]
  unfold second
  rw [show (∫ x, (projection (‖v‖ • e) x)^2 ∂reference 3) = ∫ x, ‖v‖^2 * (projection e x)^2 ∂reference 3 from congrArg _ scale,
    integral_const_mul]
  change _ * second e = _
  rw [axis_second]
  ring

theorem covariance (u v : E 3) : (∫ x, projection u x * projection v x ∂reference 3) = inner ℝ u v /3 := by
  have add : second (u+v) = second u + second v + 2*(∫ x, projection u x * projection v x ∂reference 3) := by
    have expand (x : E 3) : (projection (u+v) x)^2 =
        ((projection u x)^2 + (projection v x)^2) + 2*(projection u x*projection v x) := by
      simp only [projection,inner_add_left]
      ring
    unfold second
    simp_rw [expand]
    rw [integral_add (f := fun x => (projection u x)^2 + (projection v x)^2)
      (g := fun x => 2*(projection u x * projection v x)) ((square_integrable _).add (square_integrable _)) ((product_integrable _ _).const_mul _),
      integral_add (square_integrable _) (square_integrable _),integral_const_mul]
  rw [second_moment,second_moment,second_moment,norm_add_sq_real] at add
  linarith

end
end DistinctCycleLengths.V2K14Fixed.Sphere
