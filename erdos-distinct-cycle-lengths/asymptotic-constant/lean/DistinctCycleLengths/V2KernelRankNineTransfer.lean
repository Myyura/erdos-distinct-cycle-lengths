module
public import DistinctCycleLengths.V2KernelDeletionCharacters

/-! The CKPT09-to-CKPT10 scalar change on the same physical cycle
weights. The rank-nine row verification remains a separate premise. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Real Mesh
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def previousKappa : ℝ := 849/1000
def previousSource (w : ℝ) := (8/3-previousKappa)*w-previousKappa*w*log w/log 2
def sourceRatio : ℝ := 1699/1698

theorem reprice (w : ℝ) : entropyValue w =
    sourceRatio*previousSource w - (8/3)*(sourceRatio-1)*w := by
  unfold previousSource previousKappa entropyValue kappa sourceRatio
  ring

theorem rank_nine_transfer {m n : ℕ} (G : Edges m n) (w : Actual G → ℝ)
    (rank : m+1=n+9) (minimum : 3*n≤2*m) (girth : ∀ c : Actual G,3≤c.val.card)
    (pos : ∀ c,0≤w c) (unit : ∀ e : Fin m,(∑ c,if e∈c.val then w c else 0)=1)
    (old : 17084222678/(10:ℝ)^12 ≤ (∑ c,previousSource (w c))-9*(2*previousKappa/beta)) :
    453/100000 < (∑ c,entropyValue (w c))-9*(2*kappa/beta) ∧
      Coverage G stateMass kernelPaying := by
  have edges : m≤24 := by omega
  have mass : (∑ c,w c)≤8 := by
    have bound : 3*(∑ c,w c) ≤ (m:ℝ) := by
      rw [←count_loads G w unit,mul_sum]
      exact sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (by exact_mod_cast girth c) (pos _))
    have em : (m:ℝ)≤24 := by exact_mod_cast edges
    linarith only [bound,em]
  have newSum : (∑ c,entropyValue (w c)) =
      sourceRatio*(∑ c,previousSource (w c)) - (8/3)*(sourceRatio-1)*(∑ c,w c) := by
    simp_rw [reprice];rw [sum_sub_distrib,←mul_sum,←mul_sum]
  have newBudget : 453/100000 < (∑ c,entropyValue (w c))-9*(2*kappa/beta) := by
    rw [newSum]
    unfold previousKappa beta at old
    unfold sourceRatio kappa beta
    linarith only [old,mass]
  refine ⟨newBudget,kernel_payment_of_weights G w pos unit ?_⟩
  have r : (m:ℝ)-n+1=9 := by exact_mod_cast (by omega : (m:ℤ)-n+1=9)
  rw [r]
  unfold kappa beta at newBudget
  unfold alpha beta kappa
  linarith only [newBudget]

end
end DistinctCycleLengths.V2.TwoState.Hull
