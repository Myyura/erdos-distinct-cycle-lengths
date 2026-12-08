module
public import DistinctCycleLengths.RateSubdivisionList
public import DistinctCycleLengths.RawMeshBudget
public import DistinctCycleLengths.RateSparsity

/-! One genuine feasible mesh family gives a finite scored list of
labelled graph subdivisions in a prescribed-order matching. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Finset Mesh PackingGeom
open scoped Classical
noncomputable section

structure Stage where
  g : ℕ
  Q : ℕ
  y : MeshBlock g → ℝ
  feasible : y ∈ Mesh.feasible multiplicity

namespace Stage
variable (A : Stage)
abbrev Source := MeshBlock A.g
abbrev m (i : A.Source) := blockEdges i
abbrev n (i : A.Source) := i.val.2.1.val
abbrev graph (i : A.Source) : Edges (A.m i) (A.n i) := i.val.2.2
abbrev Sampled (k H v : ℕ) := (i : A.Source) × Outcome (A.m i) (k*A.Q) H v

def edge {k H v : ℕ} (z : A.Sampled k H v) := labels (A.graph z.1) z.2
def initial {k H v : ℕ} (z : A.Sampled k H v) := (A.Q:ℝ)*A.y z.1*retained (A.graph z.1) (theta A.Q) z.2
def score {k H v : ℕ} (z : A.Sampled k H v) : ℝ := if legal (A.graph z.1) z.2 then blockRank z.1 else 0

theorem theta_bounds (hQ : 2 ≤ A.Q) : 0 < theta A.Q ∧ theta A.Q ≤ 1 := by
  unfold theta; refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast (show 1 ≤ A.Q by omega)

theorem source_properties (i : A.Source) :
    connectedOn (A.graph i) univ univ = true ∧ 0 < blockRank i ∧ (cycles (A.graph i)).card ≤ A.g^2 := by
  have hb := i.property
  simp only [catalogue,mem_filter,mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq] at hb
  have conn : connectedOn (A.graph i) univ univ = true :=
    (Subdivision.cut_iff_vertex _ _).mpr (by simpa using EarCount.block_connected (G := A.graph i) hb.1.1)
  refine ⟨conn,(cycles_nonempty_iff_rank _ conn).mp ?_,hb.1.2⟩
  obtain ⟨j,hj⟩ := catalogue_uses_slot i
  change 0 < ((cycles (A.graph i)).filter (fun s => s.card = j.val+1)).card at hj
  obtain ⟨c,hc⟩ := card_pos.mp hj
  exact ⟨c,(mem_filter.mp hc).1⟩

theorem total_source (hg : 0 < A.g) : (∑ i, A.y i) ≤ A.g*meshRank A.y := by
  unfold meshRank
  rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hg.ne' : (A.g:ℝ)≠0)]
  apply sum_le_sum; intro i _
  apply le_mul_of_one_le_right (A.feasible.1 i)
  exact_mod_cast (A.source_properties i).2.1

theorem initial_nonneg {k H v : ℕ} (hQ : 2 ≤ A.Q) (z : A.Sampled k H v) : 0 ≤ A.initial z :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (A.feasible.1 z.1))
    (retained_bounds _ (A.theta_bounds hQ).1.le (A.theta_bounds hQ).2 _).1

theorem score_nonneg {k H v : ℕ} (z : A.Sampled k H v) : 0 ≤ A.score z := by unfold score; split_ifs <;> positivity

theorem total_rank {k H v D : ℕ} (hg : 0 < A.g) (hH : 0 < H) (hQ : 2 ≤ A.Q)
    (maxTickets : ∀ i (x : Sample (A.m i) (k*A.Q)), ticket v x ≤ D)
    {ε : ℝ} (errors : ∀ i : A.Source, (A.m i:ℝ)*(1-theta A.Q)^(k*A.Q) +
      (2*(A.m i:ℝ)+((cycles (A.graph i)).card:ℝ)^2)*theta A.Q+(D:ℝ)^2/H ≤ ε) :
    (1-ε)*A.Q*A.g*meshRank A.y ≤ ∑ z : A.Sampled k H v, A.score z*A.initial z := by
  rw [Fintype.sum_sigma]
  have ht := A.theta_bounds hQ
  have eq : (1-ε)*A.Q*A.g*meshRank A.y = ∑ i, (A.Q*A.y i*(blockRank i:ℝ))*(1-ε) := by
    unfold meshRank; field_simp [show (A.g:ℝ)≠0 by exact_mod_cast hg.ne']
    simp only [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [eq]; apply sum_le_sum; intro i _
  have per := retained_total (A.graph i) hH (maxTickets i) _ ht.1.le ht.2
  have lo : 1-ε ≤ ∑ z : Outcome (A.m i) (k*A.Q) H v, retained (A.graph i) (theta A.Q) z := by linarith [errors i]
  apply (mul_le_mul_of_nonneg_left lo (show 0 ≤ (A.Q:ℝ)*A.y i*(blockRank i:ℝ) by positivity [A.feasible.1 i])).trans
  rw [mul_sum]; apply le_of_eq; apply sum_congr rfl; intro z _
  by_cases hz : legal (A.graph i) z <;> simp [score,initial,retained,hz]; ring

private theorem rawSlots (j : ℕ) : (∑ b, A.y b * (cycleCount (A.graph b) (j+1) : ℝ)) ≤ 1 := by
  by_cases good : j < 4*A.g^2
  · apply le_trans _ (A.feasible.2 ⟨j,good⟩)
    unfold slotLoad; apply le_of_eq; apply sum_congr (by ext; simp); intro i _; apply mul_comm
  · have zero (b : A.Source) : cycleCount (A.graph b) (j+1) = 0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro c hc
      have card : c.card=j+1 := (mem_filter.mp hc).2
      have max := b.val.1.isLt
      have le : c.card ≤ A.m b := by simpa using c.card_le_univ
      change c.card ≤ b.val.1.val at le; omega
    simp [zero]

theorem single_length {k H v : ℕ} (hH : 0 < H) (hQ : 2 ≤ A.Q) (t : ℕ) :
    (∑ z : A.Sampled k H v, if Sum.inl t ∈ A.edge z then A.initial z else 0) ≤ 1 := by
  have sm := smoothed_of_slots A.m A.n A.graph A.y A.Q hQ A.rawSlots
  apply le_trans _ (length_load_nat (B := k*A.Q) A.m A.n A.graph A.y A.Q hQ A.feasible.1 sm t)
  rw [Fintype.sum_sigma]; apply sum_le_sum; intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (RateList.length_load (B := k*A.Q) (v := v) (A.graph i) hH _ (A.theta_bounds hQ).1.le (A.theta_bounds hQ).2 t)
    (mul_nonneg (Nat.cast_nonneg A.Q) (A.feasible.1 i)))
  rw [mul_sum]; apply le_of_eq; apply sum_congr rfl; intro z _
  by_cases h : Sum.inl t ∈ labels (A.graph i) z <;> simp [edge,initial,h]

theorem single_budget {k H v : ℕ} (hg : 0 < A.g) (hv : 0 < v) (hH : 0 < H) (hQ : 2 ≤ A.Q) (b : Fin H) :
    (∑ z : A.Sampled k H v, if Sum.inr b ∈ A.edge z then A.initial z else 0) ≤
      (((A.Q:ℝ)^2*A.g^2*meshCost A.y)/v+A.Q*A.g*meshRank A.y)/H := by
  rw [Fintype.sum_sigma]
  have ht := A.theta_bounds hQ
  calc
    _ ≤ ∑ i, (A.Q:ℝ)*A.y i*((((A.m i:ℝ)/theta A.Q)/v+1)/H) := by
      apply sum_le_sum; intro i _
      apply le_trans _ (mul_le_mul_of_nonneg_left (RateList.budget_load (B := k*A.Q) (A.graph i)
        hv hH _ ht.1 ht.2 b) (mul_nonneg (Nat.cast_nonneg _) (A.feasible.1 i)))
      rw [mul_sum]; apply le_of_eq; apply sum_congr rfl; intro z _
      by_cases h : Sum.inr b ∈ labels (A.graph i) z <;> simp [edge,initial,h]
    _ = ((A.Q:ℝ)^2*(∑ i, A.y i*(A.m i:ℝ))/v+A.Q*∑ i, A.y i)/H := by
      simp only [mul_div_assoc',← sum_div]
      congr 1; simp only [theta,div_div_eq_mul_div,div_one,mul_add,mul_one,← sum_add_distrib,mul_sum,sum_div]
      apply sum_congr rfl; intro i _; ring
    _ ≤ _ := by
      have ge : (A.g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      have cost : (A.g:ℝ)^2*meshCost A.y = ∑ i, A.y i*(A.m i:ℝ) := by unfold meshCost; field_simp [ge]
      rw [mul_assoc ((A.Q:ℝ)^2),cost,mul_assoc (A.Q:ℝ)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply add_le_add_right; exact mul_le_mul_of_nonneg_left (A.total_source hg) (Nat.cast_nonneg A.Q)

end Stage
end
end DistinctCycleLengths.RateList
