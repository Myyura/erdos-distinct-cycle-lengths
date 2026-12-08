module

public import DistinctCycleLengths.MeshRelabel
public import DistinctCycleLengths.MeshSubdivisionGraph
public import DistinctCycleLengths.MeshRefinement

/-! Assign consecutive labels to a subdivision and count its cycles by
length in the actual finite catalogue. -/

@[expose] public section
namespace DistinctCycleLengths.Mesh.Subdivision
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m n : ℕ}

def unitGraph (G : Edges m n) (d : Fin m → ℕ) :=
  labelled (Fintype.equivFin (Seg d)) (Fintype.equivFin (Node (Fin n) d)) (segments G d)

theorem mem_cycles_iff (G : Edges m n) (s : Finset (Fin m)) :
    s ∈ cycles G ↔ Cycle G s := by simp [cycles, cycleSet_iff]

def labelledCycleEquiv (G : Edges m n) (d : Fin m → ℕ) :
    ↥(cycles G) ≃ ↥(cycles (unitGraph G d)) :=
  (Equiv.subtypeEquivRight (mem_cycles_iff G)).trans <|
    (cycleEquiv G d).trans <|
    (Fintype.equivFin (Seg d)).finsetCongr.subtypeEquiv (fun s => by
      change Cycle (segments G d) s ↔ (s.map _) ∈ cycles _
      rw [cycles, mem_filter]
      simpa only [unitGraph, mem_univ, true_and] using (labelled_cycle (Fintype.equivFin (Seg d)) (Fintype.equivFin (Node (Fin n) d)) (segments G d) s).symm)

theorem labelledCycle_length (G : Edges m n) (d : Fin m → ℕ) (c : ↥(cycles G)) :
    ((labelledCycleEquiv G d c).val).card = ∑ e ∈ c.val, (d e+1) := by
  change ((lift d c.val).map _).card = _
  rw [card_map, lift_card]

theorem cycleCount_subdivision (G : Edges m n) (d : Fin m → ℕ) (j : ℕ) :
    cycleCount (unitGraph G d) j =
    ((cycles G).filter (fun s => ∑ e ∈ s, (d e + 1) = j)).card := by
  let f (s : Finset (Fin (Fintype.card (Seg d)))) := if s.card = j then 1 else 0
  calc
    _ = ∑ c : ↥(cycles (unitGraph G d)), f c.val := by
      rw [sum_coe_sort _ f]
      simp [f,cycleCount]
    _ = ∑ c : ↥(cycles G), f (labelledCycleEquiv G d c).val :=
      ((labelledCycleEquiv G d).sum_comp (fun c => f c.val)).symm
    _ = _ := by
      simp_rw [f, labelledCycle_length]
      rw [sum_coe_sort (cycles G) (fun s => if ∑ e ∈ s, (d e+1) = j then 1 else 0)]
      simp

theorem card_subdivision_cycles (G : Edges m n) (d : Fin m → ℕ) :
    (cycles (unitGraph G d)).card = (cycles G).card := by
  simpa using (Fintype.card_congr (labelledCycleEquiv G d)).symm

theorem full_edge_count (d : Fin m → ℕ) : Fintype.card (Seg d) = ∑ e, (d e+1) := by
  simp [Seg]

theorem full_vertex_count (d : Fin m → ℕ) : Fintype.card (Node (Fin n) d) = n + ∑ e, d e := by
  simp [Node]

theorem subdivision_rows_of_bounds {k : ℕ} (hk : 0 < k)
    (rbound : ∀ b : MeshBlock k, blockRank b ≤ 8*k)
    (blocks : ∀ (b : MeshBlock k) (d : Fin b.val.1.val → ℕ),
      isCyclicBlock (unitGraph b.val.2.2 d) = true) : HasSubdivisionRows k := by
  intro b x hp
  let d (e : Fin b.val.1.val) := edgeLength x e - 1
  have de (e) : d e + 1 = edgeLength x e := Nat.sub_add_cancel (edgeLength_pos x e)
  let G := b.val.2.2
  let G' := unitGraph G d
  let h := 4*k
  have hh : (0 : ℝ) < h := by dsimp [h]; positivity
  have cost : (∑ e, edgeLength x e : ℕ) < 2*h*blockRank b := by
    unfold sampleProfit at hp
    change 0 < 2 * (blockRank b : ℝ) / h - ((∑ e, edgeLength x e : ℕ) : ℝ)/(h:ℝ)^2 at hp
    field_simp at hp
    exact_mod_cast (by linarith : ((∑ e, edgeLength x e : ℕ) : ℝ) < 2*(h:ℝ)*(blockRank b : ℝ))
  have rb : blockRank b ≤ 2*h := by dsimp [h]; linarith [rbound b]
  have emax : Fintype.card (Seg d) ≤ 4*h^2 := by
    rw [full_edge_count]
    simp_rw [de]
    nlinarith [Nat.mul_le_mul_left (2*h) rb]
  have rpos : 0 < blockRank b := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at cost
  have orig := rpos
  change 0 < b.val.1.val + 1 - b.val.2.1.val at orig
  have vbound : Fintype.card (Node (Fin b.val.2.1.val) d) ≤ Fintype.card (Seg d) := by
    rw [full_vertex_count,full_edge_count,sum_add_distrib]
    simp; omega
  let c : BlockCode h := ⟨⟨Fintype.card (Seg d),by omega⟩,⟨Fintype.card (Node (Fin b.val.2.1.val) d),by omega⟩,G'⟩
  have bm := b.property
  simp only [catalogue, mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq] at bm
  have boundq : (cycles G').card ≤ h^2 := by
    rw [show (cycles G').card = (cycles G).card from card_subdivision_cycles G d]
    dsimp [h,G]
    nlinarith [bm.1.2]
  obtain ⟨j,hj⟩ := bm.2
  obtain ⟨s, hs⟩ := card_pos.mp hj
  have hs' : s ∈ cycles G := (mem_filter.mp hs).1
  let T := (labelledCycleEquiv G d) ⟨s,hs'⟩
  have tpos := cycle_size_pos T.property
  have tle := card_le_univ T.val
  simp only [Fintype.card_fin] at tle
  have occupied : ∃ j : Fin (4*h^2), 0 < cycleCount G' (j.val+1) := by
    refine ⟨⟨T.val.card-1,by omega⟩, card_pos.mpr ⟨T.val,mem_filter.mpr ⟨T.property,?_⟩⟩⟩
    dsimp; omega
  have hc : c ∈ catalogue h := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨blocks b d,boundq⟩,occupied⟩
  refine ⟨⟨c,hc⟩,?_,?_,?_⟩
  · change Fintype.card (Seg d)+1-Fintype.card (Node (Fin b.val.2.1.val) d) = _
    rw [full_vertex_count,full_edge_count,sum_add_distrib]
    simp [blockRank]; omega
  · change Fintype.card (Seg d) = _
    simp_rw [full_edge_count,de]
  · intro j
    change cycleCount (unitGraph G d) _ = _
    rw [cycleCount_subdivision]
    simp [d,sampleCount,G, Nat.sub_add_cancel (edgeLength_pos x _)]

end
end DistinctCycleLengths.Mesh.Subdivision
