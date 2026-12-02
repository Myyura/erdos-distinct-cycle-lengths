module
public import DistinctCycleLengths.StructurePaperCut
public import DistinctCycleLengths.CutoffConsequences
public import DistinctCycleLengths.PrescribedOrderMatching

/-! Downstream consequences of the two graph-theoretic inputs in the proof of Lemma 4.1. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter Mesh Mesh.Cutoff

theorem theorem_1_3_of_rigid_inputs (h : RigidApex.DeletionInputs) : Paper.effectiveApproximation :=
  theorem_1_3_of_balanced ⟨256000, by norm_num, Structure.balanced_block_cut h⟩

theorem matching_of_rigid_inputs (h : RigidApex.DeletionInputs) : PrescribedMeshMatching := by
  obtain ⟨a,b,_,bp,errors⟩ := (theorem_1_3_of_rigid_inputs h).1
  exact prescribed_matching_of_mesh_upper ⟨b,bp,errors.mono (fun _ bounds => bounds.2)⟩

end DistinctCycleLengths
