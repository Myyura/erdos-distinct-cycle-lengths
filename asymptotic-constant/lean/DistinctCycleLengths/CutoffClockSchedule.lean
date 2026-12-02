module
public import DistinctCycleLengths.CutoffAssembly

/-! Finite stages and parameters of the cost-sensitive stopping rule. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff

structure StageSchedule where
  threshold : ℕ→ℝ
  duration : ℕ→ℝ
  positive : ∀i,0<threshold i
  nonnegative : ∀i,0≤duration i
  steps : ℕ

end DistinctCycleLengths.Mesh.Cutoff
