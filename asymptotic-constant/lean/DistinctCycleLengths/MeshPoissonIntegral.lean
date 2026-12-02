module

public import DistinctCycleLengths.MeshPoisson
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Poisson slot integral on the positive half-line, including slot zero. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section

private theorem deriv_mass_succ (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t => mass t (j+1)) (mass x j - mass x (j+1)) x := by
  have h := ((hasDerivAt_neg x).exp.mul (hasDerivAt_pow (j+1) x)).div_const ((j+1).factorial:ℝ)
  convert h using 1
  · rfl
  · simp only [mass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel,pow_succ]
    field_simp
    ring

private theorem deriv_partial (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ range (j+1), mass t i) (-(mass x j)) x := by
  induction j with
  | zero =>
    simpa [mass] using (hasDerivAt_neg x).exp
  | succ j ih =>
    simp_rw [sum_range_succ _ (j+1)]
    convert ih.add (deriv_mass_succ j x) using 1
    ring

private theorem mass_limit (j : ℕ) :
    Tendsto (fun t => mass t j) atTop (𝓝 0) := by
  have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) 1 zero_lt_one).div_const
    (j.factorial:ℝ)
  simpa [mass,mul_comm] using lim

private def primitive (k : ℝ) (j : ℕ) (x : ℝ) : ℝ := -(∑ i ∈ range (j+1), mass (k*x) i)/k

private theorem primitive_deriv {k : ℝ} (hk : 0 < k) (j : ℕ) (x : ℝ) :
    HasDerivAt (primitive k j) (mass (k*x) j) x := by
  have h := (((deriv_partial j (k*x)).comp x (hasDerivAt_const_mul k)).neg).div_const k
  convert h using 1
  · rfl
  · field_simp

private theorem primitive_limit {k : ℝ} (hk : 0 < k) (j : ℕ) :
    Tendsto (primitive k j) atTop (𝓝 0) := by
  have scale : Tendsto (fun x : ℝ => k*x) atTop atTop := tendsto_id.const_mul_atTop hk
  have lim := ((tendsto_finsetSum (range (j+1)) fun i _ => (mass_limit i).comp scale).neg).div_const k
  change Tendsto (fun x : ℝ => -(∑ i ∈ range (j+1),mass (k*x) i)/k) atTop (𝓝 0)
  simpa [Function.comp_def] using lim

theorem slot_integrable {k : ℝ} (hk : 0 < k) (j : ℕ) :
    IntegrableOn (fun t : ℝ => mass (k*t) j) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => primitive_deriv hk j x)
    (fun _ hx => mass_nonneg (mul_nonneg hk.le hx.le) j) (primitive_limit hk j)

/-- Every positive mesh slot and the zero-length rank-loss slot have the
same integral. -/
theorem slot_integral {k : ℝ} (hk : 0 < k) (j : ℕ) :
    ∫ t in Ioi (0:ℝ), mass (k*t) j = 1/k := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => primitive_deriv hk j x)
    (fun _ hx => mass_nonneg (mul_nonneg hk.le hx.le) j) (primitive_limit hk j)]
  have h0 : (∑ i ∈ range (j+1), mass 0 i) = 1 := by
    rw [sum_eq_single 0]
    · simp [mass]
    · intro i _ hi; simp [mass,zero_pow hi]
    · simp
  simp [primitive,h0,neg_div]

end
end DistinctCycleLengths.Mesh.Poisson
