module

public import DistinctCycleLengths.CutoffStageLoss
public import DistinctCycleLengths.CutoffRetained

/-! Telescoping the realized process, with the final active remainder
removed. The resulting lower bound uses only measurable functions of
original edge and cycle lengths. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) {c : ℝ} (rule : BalancedRule G c) (k : ℕ)
    (T dt : ℕ → ℝ) (hn : 0<n) (w : Fin m → ℝ)

theorem stage_final_bound (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : ∀ i,0<T i) (dp : ∀ i,0≤dt i)
    (wp : ∀ e,0 ≤ w e) (i : ℕ) :
    2*((m+1-n:ℕ):ℝ)-(∑ e,w e)-(∑ j ∈ range i,stageCharge (c:=c) G k T dt w j)-
      (3/(k:ℝ))*survivingSum G w (∑ j ∈ range i,dt j) ≤
    ∑ p,stageWeight G rule k T dt hn i w p*profit G w p := by
  let J := gross G rule k T dt hn w
  let P (i) (h : History m i) := stageState G rule k T hn w i h
  have low (j) : 2*((m+1-n:ℕ):ℝ)-(∑ e,w e)-(∑ s ∈ range j,stageCharge (c:=c) G k T dt w s) ≤ J j := by
    induction j with
    | zero => simpa [J,gross,expectAt,clockLaw,stageState,bill] using (root_valid G hn wp).2.2
    | succ j ih =>
      have inc := gross_step G rule k T dt hn w cn hk tp dp wp j
      change J j-_ ≤ J (j+1) at inc
      rw [sum_range_succ]; linarith
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have val (h) := valid_stage G rule k T hn w cn hk tp wp i h
  have save (h : History m i) : bill G w (P i h)-3/(k:ℝ)*(activeCycles G k (P i h):ℝ) ≤
      ∑ p ∈ frozen G k (P i h),profit G w p := by
    let Q := P i h
    have act := (active_estimate G k w Q (val h).2.1).2
    have cheap : ∑ b ∈ activeSet G k Q, profit G w b ≤ ∑ b ∈ activeSet G k Q, 2*(pieceRank G b:ℝ) :=
      sum_le_sum fun b _ => sub_le_self _ (sum_nonneg fun e _ => wp e)
    have split := sum_filter_add_sum_filter_not Q (active G k) (profit G w)
    change ∑ b ∈ activeSet G k Q,profit G w b + ∑ b ∈ frozen G k Q,profit G w b = bill G w Q at split
    change bill G w Q - 3/(k:ℝ)*(activeCycles G k Q:ℝ) ≤ _
    field_simp; nlinarith [mul_nonneg kp.le (sub_nonneg.mpr cheap)]
  have keep := expectAt_mono dt w dp wp save
  rw [expectAt_linear] at keep
  rw [stage_rowsum]
  apply le_trans _ keep
  have surv := active_of_valid G k w (P i) val dt dp wp
  have cap := mul_le_mul_of_nonneg_left surv (by positivity : 0 ≤ 3/(k:ℝ))
  exact sub_le_sub (low i) cap

end
end DistinctCycleLengths.Mesh.Cutoff
