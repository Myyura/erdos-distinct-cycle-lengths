module
public import DistinctCycleLengths.PackingCriteria
public import DistinctCycleLengths.MeshRounding
public import DistinctCycleLengths.CertificateFamily

/-! From subdivision packing to the actual LP, the universal metric
packing lemma, and both numerical bounds in Theorem 1.4. -/
@[expose] public section
namespace DistinctCycleLengths
open Mesh PackingGeom Finset Filter
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
theorem raw_mesh_rank_bound (packing : PackingCriterion) {k : ℕ} (y : MeshBlock k → ℝ)
    (hy : y ∈ feasible Mesh.multiplicity) :
    (∑ b, y b*(blockRank b:ℝ)) ≤ sharpCoefficient * Real.sqrt (∑ b, y b*(blockEdges b:ℝ)) := by
  let I := MeshBlock k
  let m (b : I) := blockEdges b
  let n (b : I) := b.val.2.1.val
  let G (b : I) : Edges (m b) (n b) := b.val.2.2
  have hcyc (b : I) : (cycles (G b)).Nonempty := by
    obtain ⟨j,hj⟩ := catalogue_uses_slot b
    change 0 < ((cycles (G b)).filter (fun s => s.card = j.val+1)).card at hj
    obtain ⟨c,hc⟩ := card_pos.mp hj
    exact ⟨c,(mem_filter.mp hc).1⟩
  have conn (b : I) : connectedOn (G b) univ univ = true := by
    have hb := b.property
    simp only [catalogue,mem_filter,mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq] at hb
    apply (Subdivision.cut_iff_vertex _ _).mpr
    simpa using EarCount.block_connected (G := G b) hb.1.1
  have hpos (b : I) : 0 < m b+1-n b := (cycles_nonempty_iff_rank _ (conn b)).mp (hcyc b)
  have cap (j : ℕ) : (∑ b, y b * (cycleCount (G b) (j+1) : ℝ)) ≤ 1 := by
    by_cases good : j < 4*k^2
    · simpa only [slotLoad,Mesh.multiplicity,G,mul_comm] using hy.2 ⟨j,good⟩
    · have zero (b : I) : cycleCount (G b) (j+1) = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro c hc
        have card : c.card = j+1 := (mem_filter.mp hc).2
        have bound : m b < 4*k^2+1 := b.val.1.isLt
        have le : c.card ≤ m b := by simpa using c.card_le_univ
        omega
      simp [zero]
  let R := ∑ b, y b*((m b+1-n b : ℕ):ℝ)
  let M := ∑ b, y b*(m b:ℝ)
  have sel := packing m n G y hcyc hy.1 (smoothed_of_raw m n G y cap)
  have bound : R ≤ sharpCoefficient * Real.sqrt M := by
    by_cases hr : 0 < R
    · have hM : 0 < M := by
        apply hr.trans_le
        apply sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (hy.1 b)
        have hconn := (Subdivision.cut_iff_vertex _ _).mp (conn b)
        obtain ⟨v,_⟩ := hconn.1
        exact_mod_cast (show m b+1-n b ≤ m b by have := v.isLt; omega)
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hM)).mp (coefficient_of_selections m n G conn hpos sel hr hM)
    · exact (le_of_not_gt hr).trans (mul_nonneg coefficient_bounds.1 (Real.sqrt_nonneg _))
  exact bound

set_option backward.isDefEq.respectTransparency false in
theorem meshValue_le_of_criterion (packing : PackingCriterion) {k : ℕ} (hk : 0 < k) :
    meshValue k ≤ sharpCoefficient^2 := by
  obtain ⟨y,hy,hopt⟩ := meshValue_attained k
  let R := ∑ b, y b*(blockRank b:ℝ)
  let M := ∑ b, y b*(blockEdges b:ℝ)
  have Mnon : 0 ≤ M := sum_nonneg fun i _ => mul_nonneg (hy.1 i) (Nat.cast_nonneg _)
  have bound : R ≤ sharpCoefficient * Real.sqrt M := raw_mesh_rank_bound packing y hy
  have form : meshValue k = 2*R/k - M/(k:ℝ)^2 := by
    rw [← hopt]
    unfold objective R M
    simp only [mul_sum, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl (fun b _ => by ring)
  rw [form]
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos kp)).mp
  have simpK : (2*R/k - M/(k:ℝ)^2)*(k:ℝ)^2 = 2*k*R-M := by field_simp
  rw [simpK]
  nlinarith [sq_nonneg ((k:ℝ)*sharpCoefficient-Real.sqrt M), Real.sq_sqrt Mnon,
    mul_le_mul_of_nonneg_left bound kp.le]

theorem metricPacking_of_criterion (packing : PackingCriterion) : MetricPackingBound :=
  metricPacking_of_profit (metricProfit_of_mesh_approximation
    (fun F h cap => Mesh.Poisson.eventually_mesh_rounding F h cap)
    ((eventually_gt_atTop 0).mono fun _ => meshValue_le_of_criterion packing))

theorem numericalBounds_of_criterion (packing : PackingCriterion) : Paper.numericalBounds :=
  Certificate.numericalBounds_of_metricPacking (metricPacking_of_criterion packing)

end DistinctCycleLengths
