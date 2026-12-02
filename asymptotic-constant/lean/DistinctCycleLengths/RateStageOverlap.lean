module
public import DistinctCycleLengths.RateStage

/-! Single-stage exponential overlap for any fixed target set, including
targets coming from a different mesh, and the resulting pair bound. -/
@[expose] public section
namespace DistinctCycleLengths.RateList.Stage
open Finset Mesh PackingGeom RateOverlap RateRound
open scoped Classical
noncomputable section
variable (A : Stage) {k H v D : ℕ}

theorem edge_rank (z : A.Sampled k H v) :
    (A.edge z).card ≤ (cycles (A.graph z.1)).card + ticket v z.2.1 := by
  unfold edge labels slots
  rw [card_disjSum]
  apply Nat.add_le_add
  · simpa using (card_image_le (s := univ) (f := fun i : Occ (A.graph z.1) => cycleLen z.2.1 i.val))
  · simpa using (card_image_le (s := univ) (f := z.2.2))

theorem edge_nonempty (z : A.Sampled k H v) : (A.edge z).Nonempty := by
  let h : 0 < ticket v z.2.1 := Nat.zero_lt_succ _
  let i : Fin (ticket v z.2.1) := ⟨0,h⟩
  exact ⟨Sum.inr (z.2.2 i),by simp [edge,labels,slots]⟩

theorem weighted_overlap (hg : 0 < A.g) (hH : 0 < H) (hQ : 2 ≤ A.Q)
    (maxTickets : ∀ i (x : Sample (A.m i) (k*A.Q)), ticket v x ≤ D) (maxCycles : A.g^2 ≤ D)
    (c m₀ α : ℝ) (c0 : 0 ≤ c) (cm : c ≤ m₀) (α0 : 0 ≤ α) (α1 : α ≤ 1)
    (sparse : ∀ i : A.Source, 0 < A.y i → ∀ S : Finset (Occ (A.graph i)),
      c*S.card ≤ m₀*EarCount.binaryRank (fun j : S => j.val.val))
    (tiltG : Real.exp m₀*((D:ℝ)^2*theta A.Q) ≤ α)
    (tiltB : Real.exp m₀*((D:ℝ)^2/H) ≤ α)
    (T : Finset (ℕ ⊕ Fin H)) (hT : T.card ≤ D) :
    (∑ z : A.Sampled k H v, if 2 ≤ (T∩A.edge z).card then
      A.initial z*Real.exp (c*((T∩A.edge z).card:ℝ)) else 0) ≤
      A.Q*A.g*meshRank A.y*(((D:ℝ)+1)^2*α^2) := by
  rw [Fintype.sum_sigma]
  let bnd := ((D:ℝ)+1)^2*α^2
  have ht := A.theta_bounds hQ
  calc
    _ ≤ ∑ i, (A.Q:ℝ)*A.y i*bnd := by
      apply sum_le_sum; intro i _
      by_cases y : 0 < A.y i
      · have e (j : Occ (A.graph i)) : j.val.Nonempty :=
          ((Subdivision.cycleSet_iff (A.graph i) j.val).mp (mem_filter.mp j.property).2).1.1
        have target := source_overlap (s := fun j : Occ (A.graph i) => j.val)
          Subtype.val_injective e (ticket v) hH (maxTickets i)
          (by simpa [Occ] using (A.source_properties i).2.2.trans maxCycles) (theta A.Q) c m₀ α
          ht.1.le ht.2 c0 cm α0 α1 (sparse i y) T.toLeft T.toRight (card_toLeft_le.trans hT)
          (card_toRight_le.trans hT) tiltG tiltB
        rw [toLeft_disjSum_toRight] at target
        apply le_trans _ (mul_le_mul_of_nonneg_left target (mul_nonneg (Nat.cast_nonneg _) y.le))
        rw [mul_sum]; apply sum_le_sum; intro z _
        have eq : A.edge (⟨i,z⟩ : A.Sampled k H v) = slots (fun j : Occ (A.graph i) => j.val) z := rfl
        rw [eq,inter_comm T]; split_ifs
        · unfold initial
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) y.le)
          exact mul_le_mul_of_nonneg_right (retained_bounds _ ht.1.le ht.2 z).2 (Real.exp_nonneg _)
        · simp
      · have zero := le_antisymm (le_of_not_gt y) (A.feasible.1 i)
        simp [initial,zero]
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,mul_assoc (A.Q:ℝ) (A.g:ℝ)]
      apply mul_le_mul_of_nonneg_right _ (by dsimp [bnd]; positivity)
      exact mul_le_mul_of_nonneg_left (A.total_source hg) (Nat.cast_nonneg _)

theorem pair_from_weighted_overlap {E V : Type*} [Fintype E] [DecidableEq V]
    (ed : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (c M : ℝ) (hc : 0 ≤ c)
    {D : ℕ} (hD : 2 ≤ D)
    (over : ∀ T : Finset V, T.card ≤ D →
      (∑ e, if 2 ≤ (T∩ed e).card then w e*Real.exp (c*((T∩ed e).card:ℝ)) else 0) ≤ M)
    (v x : V) (ne : v ≠ x) : pairLoad ed w v x ≤ M := by
  let T : Finset V := {v,x}
  have tc : T.card=2 := by simp [T,ne]
  apply le_trans _ (over T (tc ▸ hD))
  apply sum_le_sum; intro e _
  by_cases hit : v ∈ ed e ∧ x ∈ ed e
  · have sub : T ⊆ ed e := by intro y hy; simp only [T,mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> tauto
    have inter : T∩ed e=T := inter_eq_left.mpr sub
    simp only [ite_eq_left hit,inter,tc,le_refl,ite_true]
    apply le_mul_of_one_le_right (hw e); apply Real.one_le_exp_iff.mpr; positivity
  · rw [ite_eq_right hit]; split_ifs <;> first | exact mul_nonneg (hw e) (Real.exp_nonneg _) | exact le_rfl

end
end DistinctCycleLengths.RateList.Stage
