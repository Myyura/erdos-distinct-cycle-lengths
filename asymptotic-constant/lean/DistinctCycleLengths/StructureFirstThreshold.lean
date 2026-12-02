module
public import DistinctCycleLengths.StructureSourceRanks

/-! First threshold in Lemma 4.6: small original blocks provide tight
background, and every remaining block has rank at least its subsequence
index. Separating these two lists preserves all three resources exactly. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Poisson Exhaustion Stations
open scoped Classical Topology
noncomputable section

def escapingBlocks (F : Family) (j : ℕ) := F.pick (univ \ rankLabels F j)

theorem first_threshold (S : ℕ→Family) (block : ∀ j,(S j).Blocks) {R : ℝ} (bound : ∀ j,(S j).rank≤R) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ Tight (fun j => savedBlocks (S (φ j)) (block (φ j)) j) ∧
    ∀ j, let F := S (φ j)
      let B := (savedBlocks F (block (φ j)) j).carrier
      let E := escapingBlocks F j
      B.rank+E.rank=F.rank ∧ B.cost+E.cost=F.cost ∧ B.cycles+E.cycles=F.cycles ∧
        E.Blocks ∧ (∀ i, j≤E.blockRank i) ∧
        (j:ℝ)*(∑ i,(E.model.law i).real Set.univ) ≤ R := by
  let f (j : ℕ) (_ : Unit) (t : ℕ) := rankMass (S j) t
  obtain ⟨φ,_,inc,_,_,tails⟩ := tight_below_threshold f
    (fun j _ t => (rank_hist_bounded (S j) t).1) (fun j _ t => ((rank_hist_bounded (S j) t).2).trans (bound j))
  refine ⟨φ,inc,?_,?_⟩
  · intro ε ep
    obtain ⟨H,tail⟩ := tails (ε/2) (half_pos ep)
    refine ⟨2^H,?_⟩; intro h hh
    exact .of_forall fun j => by
      let F := S (φ j)
      let P := F.pick (rankLabels F j)
      obtain ⟨z,w⟩ := background_tails F (block (φ j)) j h
      refine ⟨z.le.trans ep.le,?_⟩
      rw [w]
      apply (background_tail_antitone P hh).trans
      apply (background_cost_tail P.model P.adm H).trans
      have cap := tail j ()
      change (∑ t∈Ico H j,rankMass F t) ≤ ε/2 at cap
      have low : rankTail P.model H ≤ ε/2 := by
        rw [show rankTail P.model H=_ from saved_rank_tail F j H]
        exact (sum_le_sum_of_subset_of_nonneg (fun _ ht => mem_Ico.mpr ⟨Nat.le_of_succ_le (mem_Ico.mp ht).1,(mem_Ico.mp ht).2⟩)
          (fun t _ _ => (rank_hist_bounded F t).1)).trans cap
      linarith only [low]
  · intro j
    let F := S (φ j)
    let L := univ \ rankLabels F j
    have bills := F.partition (rankLabels F j)
    refine ⟨bills.1,bills.2.1,bills.2.2.1,F.pick_blocks (block (φ j)) L,?_,?_⟩
    · intro i
      let a := F.label L i
      have high : j≤F.blockRank a.val := by simpa [L,rankLabels] using (mem_sdiff.mp a.property).2
      exact high
    · let e := (Fintype.equivFin ↥L).symm
      change (j:ℝ)*(∑ i,(F.model.law (e i).val).real Set.univ) ≤ R
      rw [e.sum_comp (fun a => (F.model.law a.val).real Set.univ),sum_coe_sort L (fun i => (F.model.law i).real Set.univ)]
      exact (large_multiplicity F j).trans (bound _)

end
end DistinctCycleLengths.Structure
