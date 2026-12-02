module

public import DistinctCycleLengths.CutoffAsymptotics
public import DistinctCycleLengths.CutoffBalancedBridge
public import DistinctCycleLengths.CutoffCountable
public import DistinctCycleLengths.CutoffCycleInjection

/-! Exact reduction of the inverse-linear mesh bound and Theorem 1.3
to the balanced partition of the paper's Lemma 4.3. -/
@[expose] public section
namespace DistinctCycleLengths
open Mesh Mesh.Cutoff Filter
open scoped Classical

theorem uniformCuts_of_balanced_partitions (cuts : ∃ c : ℝ, 0≤c ∧ WholeBalancedCuts c) : UniformBlockCuts := by
  obtain ⟨c,cn,h⟩ := cuts
  exact ⟨3*c,by positivity,fun G => balanced_rule_of_partitions cn h G⟩

theorem eventually_inverse_mesh_of_balanced (cuts : ∃ c : ℝ, 0≤c ∧ WholeBalancedCuts c) :
    ∃ E : ℝ, 0≤E ∧ ∀ᶠ g : ℕ in atTop, sharpCoefficient^2-E/g ≤ meshValue g :=
  eventually_inverse_mesh_of_cuts (uniformCuts_of_balanced_partitions cuts)

theorem theorem_1_3_of_balanced (cuts : ∃ c : ℝ, 0≤c ∧ WholeBalancedCuts c) : Paper.effectiveApproximation :=
  effective_of_cuts (uniformCuts_of_balanced_partitions cuts)

end DistinctCycleLengths
