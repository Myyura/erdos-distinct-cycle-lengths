module
public import DistinctCycleLengths.StructureBundleWeight

/-! A parallel bundle with at least one third of the total chord weight
contains a balanced group of entire networks. Its only possible shared
vertices are the two poles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.EarCount MetricTrees
open scoped Classical
variable {I V J X : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [DecidableEq J]
variable {g : I → V × V} {k : J → X × X} (D : Bundling g k)

theorem balanced_heavy_bundle (j : J) (w : I → ℕ) (b : ℕ) (total : ∑ i,w i=b) (cap : ∀ i,3*w i≤2*b)
    (heavy : b ≤ 3*∑ i ∈ univ.filter (fun i => D.tag i=j),w i) :
    ∃ S : Finset I, (3*∑ i ∈ S,w i ≤ 2*b) ∧ (3*∑ i ∈ univ \ S,w i ≤ 2*b) ∧
      (boundary g S).card ≤ 2 := by
  classical
  obtain ⟨S,sub,lo,hi⟩ := balanced_groups w _ heavy (fun i _ => cap i)
  have diff := sum_sdiff (f := w) (subset_univ S)
  refine ⟨S,hi,by omega,?_⟩
  let u := D.vert (k j).1
  let v := D.vert (k j).2
  have inc : boundary g S ⊆ {u,v} := by
    intro x hx
    simp only [boundary,mem_filter,mem_univ,true_and] at hx
    obtain ⟨i,hi,inc⟩ := hx.1
    have eq := (mem_filter.mp (sub hi)).2
    have ends := D.ends i
    rw [eq] at ends
    rcases ends with p|p
    · have a : u=(g i).1 := congrArg Prod.fst p
      have b : v=(g i).2 := congrArg Prod.snd p
      rcases inc with c|c <;> simp_all
    · have a : u=(g i).2 := congrArg Prod.fst p
      have b : v=(g i).1 := congrArg Prod.snd p
      rcases inc with c|c <;> simp_all
  exact (card_le_card inc).trans (by simpa using card_insert_le u {v})

variable {B W : I → Type*} (N : (i : I) → B i → External (W i) × External (W i))
variable {m n : ℕ} {G : Edges m n} (iso : EndpointIso (expand g N) G)

omit [Fintype V] [DecidableEq V] in
/-- Summing the original nonforest-edge counts over one whole bundle
gives exactly the grouped nonforest-edge count, on the same global tree. -/
theorem bundle_weight_sum (T : Finset (Fin m)) (j : J) :
    (∑ i ∈ univ.filter (fun i => D.tag i=j),networkWeight (edgeOwner iso.edge) T i) =
    networkWeight (edgeOwner ((D.groupedIso N).trans iso).edge) T j := by
  classical
  rw [←chord_weight G _ _ _]
  unfold networkWeight
  congr 1
  ext e
  obtain ⟨⟨i,b⟩,rfl⟩ := iso.edge.surjective e
  have own : edgeOwner ((D.groupedIso N).trans iso).edge (iso.edge ⟨i,b⟩) = D.tag i := by
    let z : Private (fun j => deepEdges (fun p => B (D.representation.edge p)) j) := ⟨D.tag i,⟨i,rfl⟩,b⟩
    have eq : ((D.groupedIso N).trans iso).edge z = iso.edge ⟨i,b⟩ := rfl
    rw [←eq]
    exact congrArg Sigma.fst (((D.groupedIso N).trans iso).edge.symm_apply_apply z)
  simp only [networkPart,mem_sdiff,mem_filter,mem_univ,true_and,own]
  simp [edgeOwner,and_comm]

end DistinctCycleLengths.Structure
