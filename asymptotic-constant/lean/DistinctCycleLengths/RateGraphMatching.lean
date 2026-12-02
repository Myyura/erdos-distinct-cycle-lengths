module
public import DistinctCycleLengths.RateAssemble
public import DistinctCycleLengths.RatePrepared
public import DistinctCycleLengths.RateFiniteSupport
public import DistinctCycleLengths.RateWeightedScore

/-! All finite subdivision lists are run in one matching. Only the active
stage receives positive activation weight. The score counts actual ranks. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Finset RateRound RateOrders
open scoped Classical
noncomputable section
private def tag {J : Type*} [DecidableEq J] {X : J → Type*} (w : (j : J) → X j → ℝ)
    (j : J) (z : Sigma X) := if z.1=j then w z.1 z.2 else 0

private theorem tagged_sum {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*} [∀ j, Fintype (X j)]
    (w : (j : J) → X j → ℝ) (F : Sigma X → ℝ → ℝ) (zero : ∀ z, F z 0=0) (j : J) :
    (∑ z, F z (tag w j z)) = ∑ y, F ⟨j,y⟩ (w j y) := by
  rw [Fintype.sum_sigma,sum_eq_single j]
  · simp [tag]
  · intro i _ ne; simp [tag,ne,zero]
  · simp

theorem graph_of_lists {n k minG : ℕ} {δ c B E : ℝ} (O : OrderScales n k) (e0 : 0 ≤ E)
    (schedule : StageSchedule k minG (Real.log n) δ c B)
    (A : Fin schedule.stages → Stage) (den : ∀ j, (A j).g=schedule.g j)
    (valid : ∀ j, Prepared (A j) n k j.val E) :
    Real.sqrt n*(sharpCoefficient-(3*sharpCoefficient+4*E)/k) ≤ (extremalEdges n:ℝ)+1-n := by
  let J := schedule.stages
  let N := k^10
  let D := k^6
  let T := J*N
  let X (j : Fin J) := Scheduled (A j) n k
  let ed (z : Sigma X) := (A z.1).edge z.2
  let w (j : Fin J) (y : X j) := (A j).initial y
  let score (z : Sigma X) := (A z.1).score z.2
  have k0 := O.k_pos
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by have := O.k_large; omega)
  have kn : 0<k := by exact_mod_cast k0
  have N0 : 0<N := Nat.pow_pos kn
  have J0 : 0<J := by
    by_contra! bad
    have jz : schedule.stages=0 := Nat.eq_zero_of_le_zero bad
    have t := schedule.tail; rw [jz,Nat.cast_zero,neg_zero,Real.exp_zero] at t
    have := (le_div_iff₀ k0).mp t; linarith
  let idx (j : ℕ) : Fin J := if h : j<J then ⟨j,h⟩ else ⟨0,J0⟩
  let which (i : ℕ) := idx (i/N)
  have stageOf {i : ℕ} (hi : i<T) : (which i).val=i/N := by simp [which,idx,(Nat.div_lt_iff_lt_mul N0).mpr hi]
  have sn (z : Sigma X) := (A z.1).score_nonneg z.2
  have wn (j : Fin J) (z : Sigma X) : 0 ≤ tag w j z := by unfold tag; split_ifs <;> first | exact (valid z.1).positive z.2 | exact le_rfl
  have rk (z : Sigma X) := (valid z.1).rank z.2
  have globalOverlap (j : Fin J) (U : Finset (ℕ ⊕ Fin (budgetCount n k))) (hU : U.card ≤ D) :
      (∑ z : Sigma X, if 2 ≤ (U∩ed z).card then
        tag w j z*Real.exp (((j.val:ℝ)+1)*((U∩ed z).card:ℝ)) else 0) ≤ ((k:ℝ)^90)⁻¹ := by
    let F (z : Sigma X) (a : ℝ) := if 2 ≤ (U∩ed z).card then a*Real.exp (((j.val:ℝ)+1)*((U∩ed z).card:ℝ)) else 0
    change (∑ z, F z (tag w j z)) ≤ _
    rw [tagged_sum w F (by intro z; simp [F])]
    exact (valid j).overlap U hU
  have cap (j : Fin J) (v) : load ed (tag w j) v ≤ 1 := by
    let F (z : Sigma X) (a : ℝ) := if v∈ed z then a else 0
    change (∑ z, F z (tag w j z)) ≤ _
    rw [tagged_sum w F (by intro z; simp [F])]
    exact (valid j).load v
  have d2 : 2 ≤ D := by
    apply le_trans (show 2 ≤ k by have := O.k_large; omega)
    simpa [D] using Nat.pow_le_pow_right kn (show 1 ≤ 6 by omega)
  have pair (j : Fin J) (v x) (ne : v ≠ x) : pairLoad ed (tag w j) v x ≤ ((k:ℝ)^72)⁻¹ := by
    apply (Stage.pair_from_weighted_overlap ed (tag w j) (wn j) ((j.val:ℝ)+1) _
      (by positivity) d2 (globalOverlap j) v x ne).trans
    exact inv_anti₀ (pow_pos k0 _) (pow_le_pow_right₀ O.k_one (by omega))
  have time : (T:ℝ) ≤ (k:ℝ)^11 := by
    have cmp := Nat.mul_le_mul_right N schedule.bounded
    change J*N ≤ k*N at cmp
    exact_mod_cast (by simpa [T,N,pow_succ'] using cmp : T ≤ k^11)
  obtain ⟨M,hM,bound⟩ := matching_on_support ed (tag w) which k k2 (by omega : 1 ≤ D)
    (by simp [D]) (fun z => (A z.1).edge_nonempty z.2) rk wn cap pair T time
    (fun i hi => by
      let j := which i
      have eq : j.val=i/N := stageOf hi
      refine ⟨(j.val:ℝ)+1,?_,?_⟩
      · rw [eq,← div_eq_inv_mul]
        apply (div_le_iff₀ (pow_pos k0 _)).mpr
        have hN : i < (i/N+1)*N := (Nat.div_lt_iff_lt_mul N0).mp (Nat.lt_succ_self _)
        exact_mod_cast hN.le
      · intro z
        simpa only [sum_filter] using globalOverlap j (ed z) (rk z))
    score sn
  let f (t : ℕ) := ∑ y : X (idx t), (A (idx t)).score y*w (idx t) y
  have fn (t) : 0 ≤ f t := sum_nonneg fun y _ => mul_nonneg ((A _).score_nonneg y) ((valid _).positive y)
  have stageG (j : Fin J) : Real.sqrt n*(sharpCoefficient-E/(schedule.g j)-E/k) ≤ f j.val := by
    have idxj : idx j.val=j := by simp [idx,j.isLt]
    have eq := congrArg (fun a : Fin J => ∑ y : X a, (A a).score y*w a y) idxj
    change _ ≤ ∑ y : X (idx j.val), (A (idx j.val)).score y*w (idx j.val) y
    rw [eq,← den j]; exact (valid j).gain
  have ps := schedule.matched_score k2 (Real.sqrt_nonneg _) coefficient_bounds.1 e0 f fn stageG N0
  apply ps.trans; apply le_trans _ (bound.trans (realize_matching O.n_pos (Nat.mul_div_le n (unitBudget n k)) ed score
    (fun z => (A z.1).piece O.budget_bounds.1 z.2) M hM))
  apply le_of_eq
  congr 1
  apply sum_congr rfl; intro i _
  have tagEq := tagged_sum w (fun z a => score z*a) (by simp) (which i)
  change _ = _ * (∑ z, score z*tag w (which i) z)
  rw [tagEq]; simp [f,which,score,N]

end
end DistinctCycleLengths.RateList
