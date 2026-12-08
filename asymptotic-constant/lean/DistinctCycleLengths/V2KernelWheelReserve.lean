module
public import DistinctCycleLengths.V2KernelWheelCharacters
public import DistinctCycleLengths.V2KernelCutSourceReduction
public import DistinctCycleLengths.V2SmallWheels

/-! The dyadic physical wheel source pays the constituent baseline
already at rim length four, including all three exceptional wheels. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Wheel
open Finset Mesh Mesh.EarCount
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem wheelScore_baseline (t : ℕ) (enough : 2≤t) :
    2*((t:ℚ)+2)+t*(1097/6000) ≤ wheelScore t := by
  have allowance : wheelKappa*((t:ℚ)+4)-8/3 ≤ 2*(1097/6000)*(2:ℚ)^(t+1) := by
    induction t,enough using Nat.le_induction with
    | base => norm_num [wheelKappa]
    | succ t ht ih =>
      rw [pow_succ _ (t+1),Nat.cast_succ]
      have h : (2:ℚ)≤t := by exact_mod_cast ht
      dsimp only [wheelKappa] at ih ⊢
      linarith only [ih,h]
  have pos : 0<(2:ℚ)^(t+1) := by positivity
  have fraction : -(2*(1097/6000)) ≤ (8/3-wheelKappa*((t:ℚ)+4))/(2:ℚ)^(t+1) :=
    (le_div_iff₀ pos).mpr (by linarith only [allowance])
  rw [wheelScore_closed]
  norm_num [wheelSlope,wheelKappa] at fraction ⊢
  linarith only [fraction]

/-- Physical rows include the full rim and every spoke-to-spoke arc. -/
def arcPayment (t : ℕ) : Payment (graph (t+2)) where
  I := ArcIndex t
  finite := inferInstance
  edges := edges (Nat.lt_succ_self (t+1))
  valid i := by
    cases i with
    | none => exact rim_cycle
    | some ij => exact arc_cycle (by omega) (lt_of_le_of_lt ij.1.isLt (Nat.lt_succ_self (t+1))) _
  unique := unique_edges _
  label i _ := ⟨fullWeight t i,kernelHeight (fullWeight t i)⟩

theorem arcPayment_source (t : ℕ) (enough : 2≤t) : SourceConditions (arcPayment t) := by
  constructor
  · intro s e
    apply Eq.trans _ (fullWeight_load t e)
    apply sum_congr rfl
    intro i _
    by_cases hi : e∈edges (Nat.lt_succ_self (t+1)) i <;> simp [arcPayment,hi]
  · exact fun i _ => fullWeight_bounds t i
  · intro s χ add nz
    apply (fullWeight_characters t enough χ add nz).trans_eq
    apply sum_congr rfl
    intro i _
    by_cases hi : χ (edges (Nat.lt_succ_self (t+1)) i)=0 <;> simp [arcPayment,hi]

theorem wheel_baseline_reserve (t : ℕ) (enough : 2≤t) : HasReserve (graph (t+2)) 0 := by
  refine ⟨arcPayment t,arcPayment_source t enough,fun s => ?_⟩
  have score := (Rat.cast_le (K:=ℝ)).mpr (wheelScore_baseline t enough)
  push_cast at score
  unfold sourceReserve sourceScore
  rw [show (∑ i,entropyValue ((arcPayment t).label i s).weight)=(wheelScore t:ℝ) from fullWeight_score t]
  simp only [scoreBaseline,Fintype.card_sum,Fintype.card_option,ZMod.card,Nat.cast_add,Nat.cast_one]
  push_cast
  linarith only [score]

theorem exceptional_wheel_reserves :
    HasReserve Kernels.g8033 0 ∧ HasReserve Kernels.g8034 0 ∧ HasReserve Kernels.g8035 0 :=
  ⟨reserve_transport Kernels.wheel9Iso.symm (wheel_baseline_reserve 7 (by decide)),
   reserve_transport Kernels.wheel10Iso.symm (wheel_baseline_reserve 8 (by decide)),
   reserve_transport Kernels.wheel11Iso.symm (wheel_baseline_reserve 9 (by decide))⟩

end
end DistinctCycleLengths.V2.TwoState.Hull.Wheel
