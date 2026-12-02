module
public import DistinctCycleLengths.Limit
public import DistinctCycleLengths.MeshCatalog
public import DistinctCycleLengths.TreeIntegral

/-! Statements of the four introduction theorems. Definitions here specify
proof targets. Refer to the coverage table for proven declarations. -/
@[expose] public section
namespace DistinctCycleLengths.Paper
open Filter
open scoped Topology

def limitFormula : Prop := Tendsto surplus atTop (𝓝 sharpCoefficient)

noncomputable def logScale (x : ℝ) := Real.sqrt (Real.log x * Real.log (Real.log x))
noncomputable def deficit (n : ℕ) := n + sharpCoefficient * Real.sqrt n - (extremalEdges n : ℝ)

def prescribedOrderRate : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 < deficit n) ∧ ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, deficit n ≤ ε * Real.sqrt n / logScale n

noncomputable def meshGap (k : ℕ) := sharpCoefficient^2 - Mesh.meshValue k

def effectiveApproximation : Prop :=
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k : ℕ in atTop,
    a / k ≤ meshGap k ∧ meshGap k ≤ b / k) ∧
  ∀ k : ℕ, 4 ≤ k → 1/(2*(k:ℝ)) - 1/(16*(k:ℝ)^2) ≤ meshGap k ∧
    meshGap k ≤ (14 + 8 * Real.log k) / k

def numericalBounds : Prop :=
  Real.sqrt (49/20) < sharpCoefficient ∧ sharpCoefficient ≤ Real.sqrt TreeBound.treeIntegralConstant ∧
    Real.sqrt TreeBound.treeIntegralConstant < Real.sqrt 3

end DistinctCycleLengths.Paper
