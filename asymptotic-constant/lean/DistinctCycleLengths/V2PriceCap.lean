module

public import DistinctCycleLengths.V2PriceDual

/-! Capping slot prices at two. Remove one edge from each cycle with an
expensive slot. The loss of rank is at most the number of removed edges.
Apply the finite dual to the surviving graph and charge two for every hit. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset Mesh Mesh.Subdivision Mesh.BlockSplit Mesh.EarCount
open scoped BigOperators Classical
noncomputable section

private theorem catalog_cap_row {k m n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (G : Edges m n) (hg : (cycles G).card ≤ k^2)
    {z : Slots k → ℝ} (hz : SlotDualFeasible k z) :
    2*((m+1-n : ℕ) : ℝ) - (m:ℝ)/k ≤
      ∑ j : Slots k, (cycleCount G (j.val+1):ℝ) * min (z j) 2 := by
  classical
  let expensive := univ.filter (fun j : Slots k => 2 < z j)
  let column (j : Slots k) := (cycles G).filter (fun C => C.card = j.val+1)
  let bad := expensive.biUnion column
  have badCycle {C} (hC : C ∈ bad) : C ∈ cycles G := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hC
    exact (mem_filter.mp hj).1
  let pick (C : ↥bad) : Fin m := (((mem_cycles_iff G _).mp (badCycle C.property)).1.1).choose
  have picked (C : ↥bad) : pick C ∈ C.val := Classical.choose_spec _
  let removed := bad.attach.image pick
  let kept : Finset (Fin m) := univ \ removed
  have losses : removed.card ≤ ∑ j ∈ expensive, cycleCount G (j.val+1) := by
    calc removed.card ≤ bad.attach.card := card_image_le
         _ = bad.card := card_attach
         _ ≤ _ := card_biUnion_le
  have hit {C} (hC : C ∈ bad) : ¬ C ⊆ kept := by
    intro incl
    let c : ↥bad := ⟨C,hC⟩
    have h := (mem_sdiff.mp (incl (picked c))).2
    exact h (mem_image.mpr ⟨c,mem_attach _ _,rfl⟩)
  let U : Finset (Fin n) := univ
  have ins : Inside G kept U := fun _ _ => ⟨mem_univ _,mem_univ _⟩
  let H := encoded G ins
  have leaf := leaf_estimates G (fun _ => 1) ins
  have hH : (cycles H).card ≤ k^2 := leaf.1.trans ((card_filter_le ..).trans hg)
  have nv : U.card = n := by simp [U]
  have hdet := rounded_price_cover hk (nv.symm ▸ hn) H (boundedBlocks_of_count H hH) (fun _ => 1) hz
  have nozero : roundedSlot H (fun _ => 1) 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro C hc
    obtain ⟨hc,heq⟩ := mem_filter.mp hc
    have pos := card_pos.mpr (((mem_cycles_iff H _).mp hc).1.1)
    simpa using (show C.card ≠ 0 from pos.ne') (by simpa using heq)
  have slot (j : Slots k) : roundedSlot H (fun _ => 1) (j.val+1) ≤ cycleCount G (j.val+1) := by
    apply (leaf.2 _).trans
    apply card_le_card
    intro C h
    obtain ⟨hc,_,heq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hc,by simpa using heq⟩
  have killed (j : Slots k) (hj : j ∈ expensive) : roundedSlot H (fun _ => 1) (j.val+1) = 0 := by
    apply Nat.eq_zero_of_le_zero ((leaf.2 _).trans ?_)
    apply le_of_eq (card_eq_zero.mpr ?_)
    apply eq_empty_iff_forall_notMem.mpr
    intro C h
    obtain ⟨hc,hk',heq⟩ := mem_filter.mp h
    exact hit (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hc,by simpa using heq⟩⟩) hk'
  have sums :
      (∑ j, (roundedSlot H (fun _ => 1) (j.val+1):ℝ)*z j) +
        2*(∑ j ∈ expensive, (cycleCount G (j.val+1):ℝ)) ≤
        ∑ j, (cycleCount G (j.val+1):ℝ)*min (z j) 2 := by
    rw [mul_sum]
    dsimp only [expensive]
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases high : 2 < z j
    · simp only [high, ↓reduceIte,min_eq_right high.le,killed j (mem_filter.mpr ⟨mem_univ _,high⟩)]
      push_cast
      linarith
    · simp only [high, ↓reduceIte,min_eq_left (le_of_not_gt high),add_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (slot j)) (hz.1 j)
  have cards : kept.card + removed.card = m := by
    simpa [kept] using card_sdiff_add_card_eq_card (subset_univ removed)
  have rankLoss : m + 1 - n ≤ kept.card + 1 - U.card + removed.card := by omega
  have lr : (removed.card : ℝ) ≤ ∑ j ∈ expensive, (cycleCount G (j.val+1):ℝ) := by
    exact_mod_cast losses
  have rr : ((m+1-n:ℕ):ℝ) ≤ ((kept.card+1-U.card:ℕ):ℝ) + removed.card := by exact_mod_cast rankLoss
  have cost : (kept.card:ℝ)/k ≤ (m:ℝ)/k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  simp only [nozero,Nat.cast_zero,mul_zero,zero_add,sum_const,card_univ,Fintype.card_fin,
    Nat.cast_one,nsmul_eq_mul,mul_one] at hdet
  linarith only [hdet,rr,cost,lr,sums]

/-- The cap holds simultaneously in every coordinate of any feasible dual. -/
theorem slotDual_cap {k : ℕ} (hk : 0 < k) {z : Slots k → ℝ} (hz : SlotDualFeasible k z) :
    SlotDualFeasible k (fun j => min (z j) 2) := by
  refine ⟨fun j => le_min (hz.1 j) (by norm_num),fun b => ?_⟩
  let G := b.val.2.2
  have hb := b.property
  obtain ⟨hc,hg,_⟩ := (show isCyclicBlock G = true ∧ (cycles G).card ≤ k^2 ∧
      (∃ j : Slots k, 0 < cycleCount G (j.val+1)) from by simpa [G,catalogue,and_assoc] using hb)
  have hn : 0 < b.val.2.1.val := by
    simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with h|⟨_,h|h⟩ <;> omega
  exact catalog_cap_row hk hn G hg hz

theorem exists_bounded_optimal_slot_dual {k : ℕ} (hk : 0 < k) :
    ∃ z : Slots k → ℝ, SlotDualFeasible k z ∧ (∀ j, z j ≤ 2) ∧ ∑ j, z j = k*meshValue k := by
  obtain ⟨z,hz,heq⟩ := exists_optimal_slot_dual hk
  have h := slotDual_cap hk hz
  refine ⟨_,h,fun j => min_le_right _ _,le_antisymm ?_ (slotDual_weak hk h)⟩
  exact (sum_le_sum fun j _ => min_le_left _ _).trans heq.le

end
end DistinctCycleLengths.V2
