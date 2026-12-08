module

public import DistinctCycleLengths.V2VertexRelease

/-! Proposition 8.2 with an explicit absolute constant and an induced copy
of the prescribed graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Filter SimpleGraph Asymptotics
open scoped Classical Topology
noncomputable section

/-- At every sufficiently large order n there is a connected admissible
graph containing the prescribed graph. The same constant works for all
sequences of orders, thresholds, graphs and short-cycle budgets. -/
theorem proposition_8_2 (v k : ℕ → ℕ) (T : ℕ → ℝ) (H : (n : ℕ) → SimpleGraph (Fin (v n)))
    (hv : (fun n => (v n:ℝ)) =o[atTop] (fun n => (extremalEdges n:ℝ)))
    (ht : Tendsto T atTop atTop)
    (graphs : ∀ᶠ n in atTop, (H n).Connected ∧ DistinctLengths (H n) ∧
      ((cycleSets (H n)).filter (fun C => (C.card:ℝ) < prescribedScale n*T n)).card ≤ k n) :
    ∀ᶠ n in atTop, ∃ A : SimpleGraph (Fin n), A.Connected ∧ DistinctLengths A ∧
      Nonempty (H n ↪g A) ∧ (extremalEdges n:ℝ) - edgeCount A ≤ 64*
        (1+(k n:ℝ)+prescribedScale n*Real.log (T n)/(T n)+(v n:ℝ)/prescribedScale n) :=
  prescribed_eventually_of_release vertex_release v k T H hv ht graphs

end
end DistinctCycleLengths.V2
