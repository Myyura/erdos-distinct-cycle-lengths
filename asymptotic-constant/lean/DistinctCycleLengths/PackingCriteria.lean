module
public import DistinctCycleLengths.PackingRealization
public import DistinctCycleLengths.Cactus
public import DistinctCycleLengths.SeedLabels
public import DistinctCycleLengths.MetricSpanningTrees

/-! The single-seed and finite catalog consequences of the smoothed packing
criterion. The criterion itself is proved from the subdivision matching. -/
@[expose] public section
namespace DistinctCycleLengths.PackingGeom
open Filter Finset Mesh Mesh.Subdivision
open scoped Classical

/-- Smoothed capacity in Lemma 2.1, with the target length indexed from one. -/
def Smooth {I : Type} [Fintype I] (m n : I → ℕ) (G : ∀ i, Edges (m i) (n i))
    (u : I → ℝ) (Q : ℕ) := ∀ k, (∑ i,u i * ∑ j ∈ range (k+1),
      (cycleCount (G i) (j+1) : ℝ)*slotKernel (1/(Q:ℝ)) k j) ≤ 1/(Q:ℝ)

def PackingCriterion : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (m n : I → ℕ) (G : ∀ i, Edges (m i) (n i)) (u : I → ℝ),
    (∀ i, (cycles (G i)).Nonempty) → (∀ i,0 ≤ u i) → (∀ᶠ Q in atTop,Smooth m n G u Q) →
    Selections m n G u

theorem smoothed_of_raw {I : Type} [Fintype I] (m n : I → ℕ)
    (G : ∀ i, Edges (m i) (n i)) (u : I → ℝ)
    (cap : ∀ j : ℕ, (∑ i,u i*(cycleCount (G i) (j+1) : ℝ)) ≤ 1) :
    ∀ᶠ Q : ℕ in atTop, Smooth m n G u Q := by
  filter_upwards [eventually_ge_atTop 1] with Q hQ k
  have q : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  exact smoothed_capacity (by positivity) (div_le_one_of_le₀ q (by positivity)) k _ cap

theorem cycles_nonempty_iff_rank {m n : ℕ} (G : Edges m n)
    (conn : connectedOn G univ univ = true) : (cycles G).Nonempty ↔ 0 < m+1-n := by
  have spans : MetricTrees.spans G univ := by
    simpa [MetricTrees.spans] using (cut_iff_vertex G _).mp conn
  obtain ⟨T,hT,_⟩ := MetricTrees.exists_tree_subset G spans
  have size := ((MetricTrees.mem_trees G).mp hT).2
  have cmp := T.card_le_univ
  simp only [Fintype.card_fin] at cmp
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨e,_,he⟩ := not_subset.mp (MetricTrees.no_tree_cycle G hT hc)
    have strict := card_lt_card (lt_of_le_of_ne T.subset_univ (fun eq => he (eq ▸ mem_univ _)))
    simp only [card_univ,Fintype.card_fin] at strict
    omega
  · intro hr
    have lt : T.card < (univ : Finset (Fin m)).card := by simp; omega
    obtain ⟨e,_,ne⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨c,hc,_⟩ := MetricTrees.tree_exchange_cycle G hT ne
    exact ⟨c,hc.1⟩

theorem count_le_one_of_inj {m n} (G : Edges m n)
    (hd : Set.InjOn (fun c : Finset (Fin m) => c.card) ↑(cycles G)) (k : ℕ) :
    cycleCount G k ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact hd (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem seedPropagation_of_criterion (packing : PackingCriterion) : SeedPropagation := by
  rintro _ ⟨n,H,hc,hd,hm,rfl⟩ a hlt
  let G := labelsOf H
  have cc := labels_connected hc
  by_cases pos : 0 < rank H
  · have cnt := count_le_one_of_inj G (labels_distinct hd)
    have smooth := smoothed_of_raw (I := Unit) (fun _ => edgeCount H) (fun _ => n) (fun _ => G) (fun _ => 1)
      (by intro j; simpa using (show (cycleCount G (j+1) : ℝ) ≤ 1 by exact_mod_cast cnt _))
    have sel := packing _ _ _ _ (fun _ => (cycles_nonempty_iff_rank G cc).mpr pos)
      (fun _ => zero_le_one) smooth
    have lower := eventual_surplus_of_selections (a := a) _ _ _ (fun _ => cc) (fun _ => pos) sel
      (by simpa [rank] using (Nat.cast_pos.mpr pos : (0:ℝ) < rank H))
      (by simpa [rank] using (Nat.cast_pos.mpr hm : (0:ℝ) < edgeCount H))
    apply lower
    simpa [rank] using hlt
  · have hzero : rank H = 0 := Nat.eq_zero_of_not_pos pos
    rw [hzero,Nat.cast_zero,zero_div] at hlt
    exact cactus_asymptotic_lower (hlt.trans (Real.sqrt_pos.mpr (by norm_num)))

end DistinctCycleLengths.PackingGeom
