module

public import DistinctCycleLengths.PackingBinMatching

/-! Finite quantitative cost-bin rounding for subdivisions. Type counts are
controlled separately and the total cost follows from the upper endpoint of
each bin. -/
@[expose] public section
namespace DistinctCycleLengths.PackingLabels
open Finset HadwigerLean HypergraphMatching
open scoped Classical
noncomputable section
variable {B E V I : Type*} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

omit [DecidableEq E] in
theorem sum_group_subset (group : E → B) (w : E → ℝ) (J : Finset B) :
    ∑ b ∈ J, mass group w b = load w (fun e => group e ∈ J) := by
  rw [load,sum_filter,← sum_groups group (fun e => if group e ∈ J then w e else 0)]
  have atBin (b : B) : mass group (fun e => if group e ∈ J then w e else 0) b =
      if b ∈ J then mass group w b else 0 := by
    have at_b (x : Member group b) : group x.val = b := x.property
    by_cases h : b ∈ J <;> simp [mass,h,at_b]
  simp only [atBin,sum_ite_mem,univ_inter]

omit [Fintype E] [DecidableEq E] in
private theorem cost_count (group : E → B) (S : Finset E) (N : B → ℕ)
    (cap : ∀ J : Finset B, (S.filter (fun e => group e∈J)).card ≤ ∑ b ∈ J, N b)
    (cost : E → ℝ) (hi : B → ℝ) (nonneg : ∀ b, 0 ≤ hi b) (bound : ∀ e, cost e ≤ hi (group e)) :
    (∑ e ∈ S, cost e) ≤ ∑ b, (N b : ℝ)*hi b := by
  calc
    _ ≤ ∑ e ∈ S, hi (group e) := sum_le_sum fun e _ => bound e
    _ = ∑ b, ∑ e ∈ S.filter (fun e => group e=b), hi (group e) := by
      exact (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro b _
      have h := cap {b}
      simp only [mem_singleton,sum_singleton] at h
      have eq : (∑ e ∈ S.filter (fun e => group e=b), hi (group e)) =
          ∑ _e ∈ S.filter (fun e => group e=b), hi b := sum_congr rfl fun _ he => congrArg hi (mem_filter.mp he).2
      rw [eq,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (nonneg b)

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- The width is measured in unscaled integer edge-cost units. The bounds
work for each finite sample space and make all errors explicit. -/
theorem select_cost_bins (kind : E → I) (cost w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (slots : E → Finset V) (nonempty : ∀ e, (slots e).Nonempty)
    (r : ℕ) (hr : 2≤r) (hs : ∀ e, (slots e).card+1 ≤ r)
    (k : ℕ) {width : ℝ} (widthPos : 0<width) (cost0 : ∀ e, 0≤cost e)
    (bounded : ∀ e, cost e ≤ k*width)
    {ξ η α a : ℝ} (hξ : 0<ξ) (hξ₁ : ξ≤1) (hη : 0<η) (hα : 0≤α) (slack : α≤1-η) (cut : 0<a)
    (unit : ∀ v, load w (fun e => v ∈ slots e) ≤ 1)
    (pair : ∀ u v : V, u ≠ v → α*load w (fun e => u ∈ slots e ∧ v ∈ slots e) ≤ Theorem2.matchingMu r ξ-η)
    (mix : 1/a ≤ Theorem2.matchingMu r ξ-η)
    (L : ℕ) (hL : 0<L) (pool : (α*∑ e,w e)/L ≤ 1-η) (poolPair : 1/(L : ℝ) ≤ Theorem2.matchingMu r ξ-η) :
    ∃ S : Finset E, Set.Pairwise (S : Set _) (fun e f => Disjoint (slots e) (slots f)) ∧
      (∀ i, let W := load w (fun e => kind e=i)
        ((S.filter (fun e => kind e=i)).card : ℝ) ≤ α*W ∧
        α*W - (k+1:ℕ)*(a+1) - ξ*((Fintype.card V : ℝ) + α*(∑ e,w e) + r*L) ≤
          ((S.filter (fun e => kind e=i)).card : ℝ)) ∧
      (∑ e ∈ S, cost e) ≤ α*((∑ e, w e*cost e)+width*∑ e,w e) := by
  let group (e : E) : I × Fin (k+1) :=
    (kind e,⟨⌊cost e / width⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le ((div_le_iff₀ widthPos).mpr (bounded e)))⟩)
  let lo (b : I × Fin (k+1)) : ℝ := b.2.val*width
  let W := mass group w
  let N := quota W α a
  have cap (b) : (N b : ℝ) ≤ α*W b := quota_le W (mass_nonneg group w hw) hα b
  have whole : (∑ b, (N b : ℝ)) ≤ α*∑ e,w e := by
    rw [← sum_groups group w,mul_sum]; exact sum_le_sum (fun b _ => cap b)
  have lower (e) : lo (group e) ≤ cost e := by
    apply (le_div_iff₀ widthPos).mp
    exact Nat.floor_le (div_nonneg (cost0 e) widthPos.le)
  have upper (e) : cost e ≤ lo (group e) + width := by
    have h := (div_le_iff₀ widthPos).mp (Nat.lt_floor_add_one (cost e/width)).le
    simpa [lo,group,add_mul] using h
  obtain ⟨M,hM,miss⟩ := match_labels group w hw slots N r hr hs hξ hξ₁ hη hα slack cap cut
    (quota_large W α a) unit pair mix L hL pool poolPair
  obtain ⟨S,hS,rows⟩ := project_bins group N slots nonempty M hM
  refine ⟨S,hS,?_,?_⟩
  · intro i
    let J := ({i} : Finset I) ×ˢ (univ : Finset (Fin (k+1)))
    have eq (e) : group e ∈ J ↔ kind e=i := by simp [group,J,eq_comm]
    have row := rows J
    simp only [eq] at row
    have Wsum : (∑ b ∈ J, W b) = load w (fun e => kind e=i) := by
      simpa only [eq] using sum_group_subset group w J
    have hi : (∑ b ∈ J, (N b : ℝ)) ≤ α*∑ b ∈ J, W b := by
      rw [mul_sum]; exact sum_le_sum fun b _ => cap b
    have low := sum_le_sum (s := J) (fun b _ => quota_loss W (mass_nonneg group w hw)
      (show α≤1 by linarith) cut.le b)
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      show J.card = k+1 by simp [J]] at low
    rw [Wsum] at hi low
    have bound := (show ((S.filter (fun e => kind e=i)).card : ℝ) ≤ ∑ b ∈ J, (N b : ℝ) by exact_mod_cast row.1)
    have gap := (show (∑ b ∈ J, (N b : ℝ)) ≤ ((S.filter (fun e => kind e=i)).card : ℝ) +
      ((privateSet N \ M.biUnion (edge group N slots)).card : ℝ) by exact_mod_cast row.2)
    refine ⟨bound.trans hi,?_⟩
    have scaled := mul_le_mul_of_nonneg_left whole hξ.le
    change α * load w (fun e => kind e=i) - _ - _ ≤ _
    change α * load w (fun e => kind e=i) - _ ≤ ∑ b ∈ J, (N b : ℝ) at low
    linarith
  · have Sbound := cost_count group S N (fun J => (rows J).1) cost (fun b => lo b+width)
      (fun b => by change 0≤(b.2.val:ℝ)*width+width; positivity) upper
    apply Sbound.trans
    have increase (b) : (N b : ℝ)*(lo b+width) ≤ α*mass group (fun e => w e*(cost e+width)) b := by
      calc
        _ ≤ (α*W b)*(lo b+width) := mul_le_mul_of_nonneg_right (cap b) (by dsimp [lo]; positivity)
        _ = α*(∑ e : Member group b, w e.val*(lo b+width)) := by
          rw [← sum_mul]; dsimp [W,mass]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hα
          exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            (add_le_add (by simpa only [e.property] using lower e.val) le_rfl) (hw _)
    calc
      _ ≤ ∑ b, α*mass group (fun e => w e*(cost e+width)) b := sum_le_sum fun b _ => increase b
      _ = _ := by
        rw [← mul_sum,sum_groups]
        congr 1
        simp_rw [mul_add,sum_add_distrib,← sum_mul,mul_comm width]

end
end DistinctCycleLengths.PackingLabels
