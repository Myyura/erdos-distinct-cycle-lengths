module
public import DistinctCycleLengths.RateGraphMatching
public import DistinctCycleLengths.RateOrders
public import DistinctCycleLengths.PrescribedMesh

/-! Lemma 4.8. Early lists use the input mesh, later lists use attained
finite mesh optima. The only upstream theorem needed here in addition
to packing is the uniform upper mesh-loss estimate of Theorem 1.3. -/
@[expose] public section
namespace DistinctCycleLengths
open Mesh Finset RateList RateOrders Filter
open scoped Classical Topology
noncomputable section

private theorem raw_cycle_bound {g : ℕ} (b : MeshBlock g) :
    (cycles b.val.2.2).card ≤ g^2 := by
  have h := b.property
  simp only [catalogue,mem_filter,mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

private theorem schedule_rows {n k minG : ℕ} {δ c B A K E : ℝ} (O : OrderScales n k)
    (s : StageSchedule k minG (Real.log n) δ c B)
    (allowance : A ≤ E) (fallback : K ≤ E) (constant : 20 ≤ E) (minimum : 2*E ≤ minG)
    (early : RateMesh k A δ c B) (later : ∀ g ≥ minG, Paper.meshGap g ≤ K/g) :
    ∀ j : Fin s.stages, ∃ F : Stage, F.g=s.g j ∧ Prepared F n k j.val E := by
  intro j
  let g := s.g j
  have hg : 0<g := (s.bounds j).2.1
  have gp : 0 < (g:ℝ) := by exact_mod_cast hg
  have small : E/(g:ℝ) ≤ 1/2 := (div_le_iff₀ gp).mpr (by
    have h : (minG:ℝ) ≤ g := by exact_mod_cast (s.bounds j).1
    linarith)
  have g1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have tj : 0 ≤ (j.val:ℝ)+1 := by positivity
  have short := s.short j
  have ct : (j.val:ℝ)+1 ≤ Real.log n/48 := (le_mul_of_one_le_right tj g1).trans short
  have m0 := tj.trans ct
  rcases s.cases j with ⟨earlyG,hi,large⟩ | lo
  · obtain ⟨y,hy,hP,test⟩ := early
    rw [earlyG]
    apply prepare O constant (by exact_mod_cast O.k_pos) le_rfl (by simpa [g,earlyG] using small) y hy
    · exact (sub_le_sub_left (div_le_div_of_nonneg_right allowance O.k_pos.le) _).trans hP
    · exact ct
    · intro b pos S
      apply sparse_of_rateTest b.val.2.2 k (j.val+1) _ _ _ _ O.k_pos tj m0 (test b pos).2
        (by simpa [earlyG] using short) _ _ S
      · rw [← max_mul_of_nonneg _ _ (sq_nonneg (k:ℝ))]
        exact hi
      · exact (mul_le_mul_of_nonneg_left (show ((cycles b.val.2.2).card:ℝ) ≤ (k:ℝ)^2 by exact_mod_cast raw_cycle_bound b) tj).trans large
  · obtain ⟨y,hy,maximal⟩ := meshValue_attained g
    apply prepare O constant hg (s.bounds j).2.2 small y hy
    · rw [maximal]
      have hval := later g (s.bounds j).1
      unfold Paper.meshGap at hval
      linarith only [hval,div_le_div_of_nonneg_right fallback gp.le]
    · exact ct
    · intro b _ S
      apply sparse_of_cycle_count b.val.2.2 g (j.val+1) _ gp tj m0 short _ S
      apply le_trans _ lo
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast raw_cycle_bound b) tj

/-- The prescribed-order matching conclusion, with B(A) chosen before L.
All dependence on the input graphs enters through the actual finite LP
and the binary ranks of their cycle-incidence vectors. -/
theorem prescribed_matching_of_mesh_upper
    (meshUpper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ g : ℕ in atTop, Paper.meshGap g ≤ K/g) :
    PrescribedMeshMatching := by
  obtain ⟨K,Kp,mesh⟩ := meshUpper
  obtain ⟨g₀,hg⟩ := eventually_atTop.mp mesh
  intro A Ap
  let E := max 20 (max A K)
  have E20 : 20 ≤ E := le_max_left _ _
  have E0 : 0 ≤ E := by linarith
  have AE : A ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have KE : K ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨3*sharpCoefficient+4*E+1,by linarith [coefficient_bounds.1],?_⟩
  intro L hL
  have Lp : 0<L := by linarith
  obtain ⟨δ,c,B,dpos,cpos,bpos,stg⟩ := RateOrders.stages hL
  refine ⟨δ,c,B,dpos,cpos,bpos,?_⟩
  let minG := max g₀ ⌈2*E⌉₊
  have minE : 2*E ≤ (minG:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right g₀ ⌈2*E⌉₊))
  have minLP : ∀ g ≥ minG, Paper.meshGap g ≤ K/g := fun g gg => hg g ((le_max_left ..).trans gg)
  have late := (prescribedIndex_atTop Lp).eventually_ge_atTop 300
  filter_upwards [late,stg minG,RateOrders.polynomial_negligible Lp 200,eventually_gt_atTop 0] with n hk sched growth np
  intro input
  let k := prescribedMeshIndex L n
  have O : OrderScales n k := ⟨hk,growth,np⟩
  obtain ⟨s⟩ := sched
  choose F den valid using schedule_rows O s AE KE E20 minE input minLP
  have matching := graph_of_lists O E0 s F den valid
  have one : 1 ≤ Real.sqrt n/(k:ℝ) := (le_div_iff₀ O.k_pos).mpr (by
    have h := O.power_le_sqrt (show 1 ≤ 200 by omega); simpa using h)
  unfold Paper.deficit
  change _ ≤ (3*sharpCoefficient+4*E+1)*Real.sqrt n/(k:ℝ)
  simp only [div_eq_mul_inv] at one matching ⊢
  linarith only [matching,one]

end
end DistinctCycleLengths
