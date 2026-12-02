module
public import DistinctCycleLengths.RateDenominators

/-! A single absolute cumulative mesh-loss constant works for every L.
The per-L test thresholds are fixed before the lower bound on the stage
denominator, and before the input order tends to infinity. -/
@[expose] public section
namespace DistinctCycleLengths.RateOrders
open Filter Finset
open scoped Classical Topology

private theorem weighted_loss {e J k : ℕ} {D : ℝ} (dp : 0<D) (kp : 0<(k:ℝ))
    (g : ℕ → ℕ) (pos : ∀ j<J, 0<(g j:ℝ))
    (early : ∀ j<e, g j=k) (late : ∀ j<J, e≤j → (k:ℝ)≤2*D*((j:ℝ)+1)*(g j))
    (tail : (∑ j ∈ (range J).filter (fun j => e≤j), ((j:ℝ)+1)*stageWeight j) ≤ 1/D) :
    ∑ j : Fin J, stageWeight j.val/(g j.val:ℝ) ≤ 3/(k:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => stageWeight j/(g j:ℝ)) J]
  have point (j) (hj : j∈range J) : stageWeight j/(g j:ℝ) ≤
      stageWeight j/k + (if e≤j then (2*D/k)*(((j:ℝ)+1)*stageWeight j) else 0) := by
    by_cases cut : e≤j
    · simp only [ite_eq_left cut]
      have positive := pos j (mem_range.mp hj)
      have frac : 1/(g j:ℝ) ≤ 2*D*((j:ℝ)+1)/k := by
        rw [div_le_div_iff₀ positive kp,one_mul]; exact late j (mem_range.mp hj) cut
      have w := weight_nonneg j
      have z := mul_le_mul_of_nonneg_right frac w
      calc
        _ = 1/(g j:ℝ)*stageWeight j := by ring
        _ ≤ _ := z
        _ = (2*D/k)*(((j:ℝ)+1)*stageWeight j) := by ring
        _ ≤ _ := le_add_of_nonneg_left (div_nonneg w kp.le)
    · simp [cut,early j (lt_of_not_ge cut)]
  have whole := sum_le_sum point
  simp only [sum_add_distrib,← sum_div,← sum_filter,← mul_sum] at whole
  have initial : (∑ j ∈ range J, stageWeight j) ≤ 1 := by
    rw [weight_sum]; linarith only [Real.exp_nonneg (-(J:ℝ))]
  have a := div_le_div_of_nonneg_right initial kp.le
  have b := mul_le_mul_of_nonneg_left tail (show 0≤2*D/k by positivity)
  have eq : (2*D/k)*(1/D) = 2/k := by field_simp
  rw [eq] at b
  change _ ≤ 3/(k:ℝ)
  linarith only [whole,a,b,show 3/(k:ℝ) = 1/k + 2/k by ring]

set_option maxHeartbeats 800000 in
theorem stages {L : ℝ} (hL : 2≤L) :
    ∃ δ c B : ℝ, 0<δ ∧ 0<c ∧ 0<B ∧ ∀ minG : ℕ, ∀ᶠ n : ℕ in atTop,
      Nonempty (StageSchedule (prescribedMeshIndex L n) minG (Real.log n) δ c B) := by
  have Lp : 0<L := by linarith
  let D := 512*L^2
  have largeD : 192*L^2≤D := by dsimp [D]; nlinarith only [sq_nonneg L]
  have d1 : 1≤D := by dsimp [D]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hL 2]
  have dp : 0<D := lt_of_lt_of_le zero_lt_one d1
  obtain ⟨e,he,tail⟩ := weight_tail dp
  let B := 96*((e:ℝ)+1)*L^2
  have bp : 0<B := by dsimp [B]; positivity
  refine ⟨1/B,1/B,B,by positivity,by positivity,bp,?_⟩
  intro minG
  have ks := prescribedIndex_atTop Lp
  have sqtop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ks)
  have small := scale_sublinear (L:=L) (a:=1/(48*((e:ℝ)+1))) Lp (by positivity)
  filter_upwards [scale_sizes hL,small,ks.eventually (log_stage_bound D dp),
    sqtop.eventually_ge_atTop (minG:ℝ),ks.eventually_ge_atTop (max minG 1)]
    with n sizes short budget minRoot minK
  let k := prescribedMeshIndex L n
  let x := Real.log n
  let J := ⌈Real.log k⌉₊
  obtain ⟨x1,lg1,top⟩ := sizes
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans minK)
  have k1 : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have xp : 0≤x := zero_le_one.trans x1
  have lg := Real.log_nonneg k1
  have lg2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith
  let g (j : ℕ) := if j<e then k else ⌊(k:ℝ)/(D*((j:ℝ)+1))⌋₊
  have ep : 0<(48*((e:ℝ)+1)) := by positivity
  change (k:ℝ) ≤ (1/(48*((e:ℝ)+1)))*x at short
  have sh : 48*((e:ℝ)+1)*k ≤ x := by
    rw [one_div_mul_eq_div] at short
    linarith only [(le_div_iff₀ ep).mp short]
  have ksx : (k:ℝ) ≤ x/48 := by nlinarith only [sh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) kp.le]
  have Jk : J≤k := Nat.ceil_le.mpr ((Real.log_le_sub_one_of_pos kp).trans (by linarith))
  have budgetJ (j : ℕ) (hj : j<J) : (j:ℝ)+1 ≤ Real.log k+2 := by
    have le : (j:ℝ)+1 ≤ J := by exact_mod_cast hj
    have lt : (J:ℝ) < Real.log k+1 := Nat.ceil_lt_add_one lg
    linarith only [le,lt]
  have late (j : ℕ) (hj : j<J) (cut : e≤j) :
      Real.sqrt k ≤ g j ∧ (g j:ℝ) ≤ k ∧ ((j:ℝ)+1)*g j ≤ (k:ℝ)/D ∧
        (k:ℝ) ≤ 2*D*((j:ℝ)+1)*g j := by
    simpa only [g,ite_eq_right (not_lt.mpr cut)] using stage_den D d1 k1 budget (budgetJ j hj)
  have bounds (j : ℕ) (hj : j<J) : minG≤g j ∧ 1≤g j ∧ g j≤k := by
    by_cases cut : j<e
    · simp [g,cut]; omega
    · obtain ⟨lo,up,_⟩ := late j hj (le_of_not_gt cut)
      have i1 : (minG:ℝ)≤g j := minRoot.trans lo
      have i2 : (1:ℝ)≤g j := (Real.one_le_sqrt.mpr k1).trans lo
      exact ⟨by exact_mod_cast i1,by exact_mod_cast i2,by exact_mod_cast up⟩
  refine ⟨⟨J,Jk,(fun i => g i.val),fun i => bounds i.val i.isLt,?_,?_,?_,?_⟩⟩
  · rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) kp,← Real.exp_log kp]
    apply Real.exp_le_exp.mpr; exact Nat.le_ceil _
  · exact weighted_loss dp kp g (fun j hj => Nat.cast_pos.mpr (bounds j hj).2.1)
      (fun j hj => ite_eq_left hj) (fun j hj h => (late j hj h).2.2.2) (tail J)
  · intro j
    by_cases cut : j.val<e
    · have le : (j.val:ℝ)+1≤e := by exact_mod_cast cut
      rw [show g j.val=k from ite_eq_left cut]
      nlinarith only [sh,mul_le_mul_of_nonneg_right le kp.le,kp.le]
    · exact (late j j.isLt (le_of_not_gt cut)).2.2.1.trans ((div_le_self kp.le d1).trans ksx)
  · intro j
    by_cases cut : j.val<e
    · left
      have ej : (j.val:ℝ)+1 ≤ (e:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right cut.le 1
      have num : 48*((j.val:ℝ)+1)*(k:ℝ)^2 ≤ B*x*Real.log k := by
        have calc1 := mul_le_mul_of_nonneg_left top (show (0:ℝ)≤48*((e:ℝ)+1) by positivity)
        have calc2 := mul_le_mul_of_nonneg_right ej (sq_nonneg (k:ℝ))
        dsimp [B]
        nlinarith only [calc1,calc2]
      refine ⟨ite_eq_left cut,?_,?_⟩
      · rw [max_self,one_div_mul_eq_div]
        have fact : ((j.val:ℝ)+1)*((k:ℝ)^2/B)*Real.log 2 ≤ ((j.val:ℝ)+1)*((k:ℝ)^2/B) :=
          mul_le_of_le_one_right (by positivity) lg2
        apply fact.trans
        rw [← mul_div_assoc,div_le_iff₀ bp]
        linarith only [num]
      · linarith only [num]
    · right
      obtain ⟨lo,up,tj,_⟩ := late j j.isLt (le_of_not_gt cut)
      exact late_scale d1 largeD xp (by exact_mod_cast (bounds j j.isLt).2.1) top lo up tj

end DistinctCycleLengths.RateOrders
