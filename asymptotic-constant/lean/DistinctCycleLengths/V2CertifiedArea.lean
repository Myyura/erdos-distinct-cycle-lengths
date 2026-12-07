module
public import DistinctCycleLengths.V2FiniteArea
public import DistinctCycleLengths.V2AreaTail
public import DistinctCycleLengths.V2KernelPayment

/-! The area of the complete rounded price envelope, including its
infinite exponential tail. The remaining graph hypothesis is explicit. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Set MeasureTheory Mesh
noncomputable section

theorem certified_area : IntegrableOn (hullPrice lines) (Ioi 0) ∧
    (∫ t in Ioi 0, hullPrice lines t) ≤ 2.4856437801652563 :=
  full_area_of_finite finite_area_plus_tail

theorem coefficient_bound_of_block_payments
    (blocks : ∀ {m n : ℕ} (G : Edges m n), isCyclicBlock G = true → Coverage G stateMass paying) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 := by
  apply coefficient_lt_of_area _ certified_area.2
  exact price_of_block_coverage stateMass stateMass_sum paying (hullPrice lines)
    (hull_continuous lines).measurable (fun t => (exp_pos' t).le.trans (exponential_le lines t))
    certified_area.1 (fun a h t _ => state_line a h t) blocks

end
end DistinctCycleLengths.V2.TwoState.Hull
