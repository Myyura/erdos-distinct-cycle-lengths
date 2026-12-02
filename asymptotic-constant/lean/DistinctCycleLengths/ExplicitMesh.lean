module
public import DistinctCycleLengths.ComputableCoefficient
public import DistinctCycleLengths.MetricCutoff

/-! The explicit two-sided estimate of Theorem 1.3 and an executable
rational approximation with a certified error at every requested precision. -/
@[expose] public section
namespace DistinctCycleLengths

theorem meshGap_explicit_upper {k : ℕ} (hk : 4≤k) :
    Paper.meshGap k ≤ (14+8*Real.log k)/k :=
  explicit_upper_of_seed_bounds (by
    intro n k H hc hd hr hm hk
    exact Mesh.Cutoff.seed_mesh_bound hc hd hr hm hk) hk

theorem meshGap_explicit {k : ℕ} (hk : 4≤k) :
    1/(2*(k:ℝ))-1/(16*(k:ℝ)^2) ≤ Paper.meshGap k ∧
    Paper.meshGap k ≤ (14+8*Real.log k)/k :=
  ⟨meshGap_lower (by omega),meshGap_explicit_upper hk⟩

/-- Correctness for the rational value computed by `searchCoefficient p`. -/
theorem coefficient_computable (p : ℕ) :
    (searchCoefficient p : ℝ) ≤ sharpCoefficient ∧
    sharpCoefficient - searchCoefficient p ≤ 1/((p:ℝ)+1) :=
  coefficient_search_error meshGap_explicit_upper p

end DistinctCycleLengths
