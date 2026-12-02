module

public import DistinctCycleLengths.CutoffThreshold
public import DistinctCycleLengths.CutoffExpectations

/-! Realized block families at the start of a dyadic interval, with the
rank-cut bill and the active-length bound paid by the initial active cycles. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) {c : ℝ} (rule : BalancedRule G c) (k : ℕ) (T : ℝ) (w : Fin m → ℝ)

def intervalChild (p : Piece G) :=
  if active G k p then live G w (refineAt G rule k T (pieceRank G p) p) else {p}
def intervalStart (P : Finset (Piece G)) := P.biUnion (intervalChild G rule k T w)
def cycleBill (p : Piece G) : ℝ := if active G k p then (pieceCycles G p).card else 0

theorem intervalChild_spec (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : 0<T) (wp : ∀ e, 0 ≤ w e)
    (p : Piece G) (good : 0 ≤ profit G w p) :
    let Q := intervalChild G rule k T w p
    Separate G Q ∧ (∀ q ∈ Q, edges G q ⊆ edges G p ∧ 0 ≤ profit G w q ∧
      (active G k q → active G k p ∧ (pieceRank G q:ℝ)<T)) ∧
    profit G w p - (4*c/T^2)*cycleBill G k p ≤ bill G w Q := by
  by_cases big : active G k p
  · let A := refineAt G rule k T (pieceRank G p) p
    obtain ⟨sep,shape,loss⟩ := refineAt_spec G rule k T cn hk tp _ p le_rfl
    have upper := cost_bound G A sep (edges G p) (fun q hq => (shape q hq).1) w wp
    have discard : bill G w A ≤ bill G w (live G w A) := by
      simp only [bill,live,sum_filter]
      apply sum_le_sum
      intro q _
      split <;> linarith
    have lower := mul_le_mul_of_nonneg_left (allowance_bounds (b:=(pieceRank G p:ℝ)) tp).2
      (mul_nonneg cn (Nat.cast_nonneg (pieceCycles G p).card))
    simp only [intervalChild,big,ite_true,cycleBill]
    refine ⟨(fun a ha b hb => sep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1),?_,?_⟩
    · intro q hq
      have s := shape q (mem_filter.mp hq).1
      exact ⟨s.1,(mem_filter.mp hq).2,fun active' => ⟨trivial,lt_of_not_ge (fun h => s.2.1 ⟨active',h⟩)⟩⟩
    · apply le_trans _ discard
      change _ ≤ ∑ q ∈ A,(2*(pieceRank G q:ℝ)-pieceCost G w q)
      rw [sum_sub_distrib,← mul_sum]
      change (∑ q ∈ A,pieceCost G w q) ≤ pieceCost G w p at upper
      change (pieceRank G p:ℝ)-_ ≤ ∑ q ∈ A,(pieceRank G q:ℝ) at loss
      unfold profit
      simp only [div_eq_mul_inv] at lower ⊢
      linarith
  · simp [intervalChild,big,cycleBill,bill,Separate,good]

theorem intervalStart_spec (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : 0<T) (wp : ∀ e, 0 ≤ w e)
    (P : Finset (Piece G)) (sep : Separate G P) (good : ∀ p ∈ P, 0 ≤ profit G w p) :
    let Q := intervalStart G rule k T w P
    Separate G Q ∧ (∀ q ∈ Q, 0 ≤ profit G w q ∧ (active G k q →
      (pieceRank G q:ℝ)<T ∧ ∃ p ∈ P, active G k p ∧ edges G q ⊆ edges G p)) ∧
    bill G w P - 4*c/T^2*(activeCycles G k P:ℝ) ≤ bill G w Q := by
  have sp (p) (hp : p ∈ P) := intervalChild_spec G rule k T w cn hk tp wp p (good p hp)
  have ds := gather_separate G P sep (intervalChild G rule k T w) (fun p hp => (sp p hp).1)
    (fun p hp q hq => ((sp p hp).2.1 q hq).1)
  refine ⟨ds.1,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,hq⟩ := mem_biUnion.mp hq
    have s := (sp p hp).2.1 q hq
    exact ⟨s.2.1,fun active' => ⟨(s.2.2 active').2,p,hp,(s.2.2 active').1,s.1⟩⟩
  · have inc := sum_le_sum (s:=P) (fun p hp => (sp p hp).2.2)
    have cnt : (activeCycles G k P:ℝ) = ∑ p ∈ P,cycleBill G k p := by
      simp only [activeCycles,activeSet,Nat.cast_sum,sum_filter,cycleBill,apply_ite Nat.cast,Nat.cast_zero]
    rw [cnt]
    change _ ≤ ∑ q ∈ P.biUnion (intervalChild G rule k T w),profit G w q
    rw [sum_biUnion (fun a ha b hb ne => ds.2 a ha b hb ne)]
    simpa only [bill,sum_sub_distrib,← mul_sum] using inc

theorem interval_cost (hk : 0<k) (tp : 0<T) (P : Finset (Piece G))
    (good : ∀ p ∈ P, 0 ≤ profit G w p) (short : ∀ p ∈ P, active G k p → (pieceRank G p:ℝ)<T) :
    activeCost G k w P ≤ 2*T/(k:ℝ)^2*(activeCycles G k P:ℝ) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [activeCost,activeCycles,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨mem,act⟩ := mem_filter.mp hp
  have small := short p mem act
  have budget := sub_nonneg.mp (good p mem)
  have q : (k:ℝ)^2 ≤ (pieceCycles G p).card := by exact_mod_cast (show k^2 ≤ (pieceCycles G p).card from Nat.le_of_lt act)
  have bigger := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*T by positivity)
  calc
    _ ≤ 2*T := budget.trans (by linarith)
    _ ≤ 2*T*((pieceCycles G p).card:ℝ)/(k:ℝ)^2 := (le_div_iff₀ (sq_pos_of_pos kp)).mpr bigger
    _ = _ := by ring

end
end DistinctCycleLengths.Mesh.Cutoff
