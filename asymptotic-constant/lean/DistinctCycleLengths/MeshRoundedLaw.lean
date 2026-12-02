module

public import DistinctCycleLengths.MetricFamilies
public import DistinctCycleLengths.MeshPoissonProduct
public import DistinctCycleLengths.MeshPoissonIntegral
public import DistinctCycleLengths.MeshRoundedGraph

/-! Integrating the finite Poisson product on each metric graph type. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset MetricFamily MeasureTheory Set
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} {ι : Type*}

abbrev samples (k m : ℕ) := Fin m → Fin ((4*k^2+1)+1)

def atom {k : ℕ} (a : samples k m) (l : Fin m → ℝ) : ℝ := joint (fun e => k*l e) a

theorem atom_measurable {k} (a : samples k m) : Measurable (atom a) := by
  unfold atom joint
  apply Finset.measurable_prod
  intro i _
  unfold capped
  split
  · apply Measurable.sub measurable_const
    apply Finset.measurable_fun_sum
    intro j _
    unfold mass; fun_prop
  · unfold mass; fun_prop

theorem atom_integrable {k} (a : samples k m) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (pos : ∀ᵐ l ∂μ, ∀ e, 0 < l e) : Integrable (atom a) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (atom_measurable a).aestronglyMeasurable ?_
  filter_upwards [pos] with l hl
  have h (y : samples k m) : 0 ≤ atom y l := joint_nonneg (fun e => mul_nonneg (Nat.cast_nonneg _) (hl e).le) y
  rw [Real.norm_eq_abs,abs_of_nonneg (h a)]
  exact (single_le_sum (fun y _ => h y) (mem_univ a)).trans_eq (joint_total _)

def weight {k} (μ : Measure (Fin m → ℝ)) (a : samples k m) := ∫ l, atom a l ∂μ

theorem weight_nonneg {k} (μ : Measure (Fin m → ℝ)) (pos : ∀ᵐ l ∂μ, ∀ e, 0 < l e)
    (a : samples k m) : 0 ≤ weight μ a := by
  apply integral_nonneg_of_ae
  filter_upwards [pos] with l hl
  exact joint_nonneg (fun i => mul_nonneg (Nat.cast_nonneg _) (hl i).le) a

theorem test_weight {k} (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ] (pos : ∀ᵐ l ∂μ, ∀ e, 0 < l e)
    (f : samples k m → ℝ) :
    ∑ a, weight μ a * f a = ∫ l, ∑ a, atom a l * f a ∂μ := by
  rw [integral_finsetSum _ (fun a _ => (atom_integrable a μ pos).mul_const (f a))]
  simp [weight,integral_mul_const]

theorem weight_total (k : ℕ) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ] (pos : ∀ᵐ l ∂μ, ∀ e, 0 < l e) :
    (∑ a : samples k m, weight μ a) = μ.real univ := by
  simpa [atom,joint_total] using test_weight μ pos (fun _ : samples k m => (1:ℝ))

theorem scaled_cost (k : ℕ) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ] (pos : ∀ᵐ l ∂μ, ∀ e, 0 < l e)
    (cost : Integrable (lengthOn (univ : Finset (Fin m))) μ) :
    (∑ a : samples k m, weight μ a * ∑ i, ((a i).val:ℝ)) ≤ k * ∫ l, lengthOn univ l ∂μ := by
  rw [test_weight μ pos,← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ (fun a _ => (atom_integrable a μ pos).mul_const _))
    (cost.const_mul _) ?_
  filter_upwards [pos] with l hl
  simpa only [atom,lengthOn,mul_sum] using total_mean (B := 4*k^2+1) (fun e => k*l e)
    (fun e => mul_nonneg (Nat.cast_nonneg _) (hl e).le)

private theorem atom_slot (G : Edges m n) (k j : ℕ) (hj : j ≤ 4*k^2) (l : Fin m → ℝ) :
    (∑ a : samples k m, atom a l * EarCount.roundedSlot G (fun e => (a e).val) j) =
      ∑ C ∈ cycles G, mass (k*lengthOn C l) j := by
  have form (a : samples k m) : (EarCount.roundedSlot G (fun e => (a e).val) j : ℝ) =
      ∑ C ∈ cycles G, if ∑ e ∈ C, (a e).val = j then 1 else 0 := by
    simp [EarCount.roundedSlot]
  simp_rw [form,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  simpa only [atom,lengthOn,mul_sum] using subset_slot (B := 4*k^2+1) (by omega : j < 4*k^2+1) (fun e => k*l e) C

theorem weighted_slot (G : Edges m n) (k j : ℕ) (hj : j ≤ 4*k^2)
    (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ] (pos : ∀ᵐ l ∂μ, ∀ e, 0 < l e) :
    (∑ a : samples k m, weight μ a * EarCount.roundedSlot G (fun e => (a e).val) j) =
      ∫ l, ∑ C ∈ cycles G, mass (k*lengthOn C l) j ∂μ := by
  rw [test_weight μ pos]
  simp_rw [atom_slot G k j hj]

end
end DistinctCycleLengths.Mesh.Poisson
