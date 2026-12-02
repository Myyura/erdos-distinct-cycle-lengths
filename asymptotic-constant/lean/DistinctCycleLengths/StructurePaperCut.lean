module
public import DistinctCycleLengths.StructureCutCases
public import DistinctCycleLengths.CutoffBalancedBridge

/-! # Lemma 4.3
The only remaining external inputs here are the two rigid-graph facts used
by Lemma 4.1. The separating subsets, their component ranks, and all cycle
counts refer to the input labelled multigraph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.Cutoff MetricTrees
open scoped Classical
variable {m n : ℕ} {G : Edges m n}

theorem balanced_block_cut_from_pairs (H : ApexInputs) : WholeBalancedCuts 256000 := by
  classical
  intro m n G hg big
  have estimate : CutWithEstimate G := by
    obtain ⟨C,small|rigid⟩ := block_centroid G hg big
    · exact small_view_case C small big
    · let F := simpleCenter C rigid
      obtain ⟨_,_,v,max⟩ := max_degree_data F.graph F.rigid
      have full : spans G univ := by simpa [spans] using EarCount.block_connected hg
      exact grouped_case (rim F v) C (rimBundle C v) (rim_light_output_from_pairs F v H max big) big full
  obtain ⟨K,⟨P,R,d,c,l,r,loss⟩,bound⟩ := estimate
  have ret : ((m+1-n : ℕ):ℝ) - (K:ℝ) ≤ (P.rank:ℝ)+(R.rank:ℝ) := by exact_mod_cast loss
  exact ⟨⟨P,R,d,c,l,r,by linarith⟩⟩

theorem balanced_block_cut (H : DeletionInputs) : WholeBalancedCuts 256000 :=
  balanced_block_cut_from_pairs H.apexInputs

end DistinctCycleLengths.Structure
