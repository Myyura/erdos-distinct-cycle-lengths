module
public import DistinctCycleLengths.PaperMeshTheorem
public import DistinctCycleLengths.OpeningAllNetworks
public import DistinctCycleLengths.RigidIndependentPairs

/-! The three rooted budgets, structural extraction, and the sharp
error at every prescribed order. All graph inputs are discharged. -/
@[expose] public section
namespace DistinctCycleLengths
open Finset Filter RigidApex Mesh Mesh.Cutoff NetworkBudget Structure Exhaustion Asymptotics
open scoped Classical

theorem rigid_deletion_inputs : DeletionInputs := deletionInputs_of_pair_bound independent_pair_bound

theorem lemma_4_4 {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ) :
    (∑ x : V with charged ρ Q.data x,(Q.nets x).rank) ≤ 8002*((Q.nets ρ.root).paths-1) ∧
    (∑ x : V with (Q.view x).stats.kind=.rigid,(Q.view x).stats.a*(Q.view x).stats.s) ≤ 8000*((Q.nets ρ.root).paths-1) ∧
    (∑ x : V with (Q.view x).stats.kind=.rigid, ∑ i∈(children ρ x).filter ((Q.view x).stats.disj),
      ((Q.view x).stats.s-2)*(Q.nets i).excess) ≤ (Q.nets ρ.root).paths-1 :=
  rooted_path_budget Q rigid_deletion_inputs

theorem graph_openings : GraphOpenings := NetworkRecursion.all_graph_openings rigid_deletion_inputs

theorem structural_extraction : Structure46 := structure_of_graph_openings graph_openings

theorem exhaustion_meshes : UniformRateMeshes := lemma_4_10_of_structure (by norm_num) lemma_4_3 structural_extraction

theorem theorem_1_2 : Paper.prescribedOrderRate := prescribed_rate_of_meshes lemma_4_8 exhaustion_meshes

theorem corollary_6_2 :
    (∀ r : ℕ,0<r → 0≤minimumError r) ∧
    (minimumError =o[atTop] (fun r : ℕ => (r:ℝ)^2/Paper.logScale r)) ∧
    (((fun n : ℕ => (extremalEdges n : ℝ)-n-sharpCoefficient*Real.sqrt n) =O[atTop] (fun _ => (1:ℝ))) ↔
      (minimumError =O[atTop] (fun r : ℕ => (r:ℝ)))) :=
  ⟨fun _ h => minimumError_nonneg h,minimum_rate_of_prescribed_order theorem_1_2,corollary_6_2_bounded_error⟩

theorem paper_main_theorems :
    Paper.limitFormula ∧ Paper.prescribedOrderRate ∧ Paper.effectiveApproximation ∧ Paper.numericalBounds :=
  ⟨theorem_1_1,theorem_1_2,theorem_1_3,theorem_1_4⟩

end DistinctCycleLengths
