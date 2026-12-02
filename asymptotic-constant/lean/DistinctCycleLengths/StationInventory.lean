module
public import DistinctCycleLengths.StationCode
public import DistinctCycleLengths.StationPathMass

/-! The actual terminal paths used by a family satisfy the projected
binary-rank budget, including the zero-coordinate allowance. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset TwoTrees Mesh.EarCount Mesh.Subdivision RigidApex
open scoped Classical
noncomputable section
variable {A V I J : Type*} {B W : I → Type*}
variable [Fintype A] [Fintype V] [Fintype I] [Fintype J] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable [DecidableEq A] [DecidableEq V] [DecidableEq I] [∀ i,DecidableEq (B i)] [∀ i,DecidableEq (W i)]
variable (tree : A → V × V) (site : I → V)
variable (station : (i : I) → B i → External (W i) × External (W i))

private theorem private_map (s : Finset (OutE A B)) (i : I) :
    (fiber s i).map (putEdge i) = s ∩ privateEdges i := by
  rw [fiber_map]
  ext e
  rcases e with a|⟨j,b⟩ <;> simp [privateEdges,belongs]

omit [Fintype A] [Fintype I] [∀ i,Fintype (W i)] [DecidableEq A] [DecidableEq I] in
theorem available_le_paths (s : J → Finset (OutE A B)) (i : I) :
    (available station s i).card ≤ (terminalPaths station i).card := by
  apply card_le_card
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩

theorem inventory_rank (s : J → Finset (OutE A B))
    (actual : ∀ j, Circuit (collapsed tree site station) (s j)) :
    ∃ d : I → ℕ, (∑ i,d i) ≤ 2*binaryRank s ∧ ∀ i, (available station s i).card+1 ≤ 2^(d i) := by
  classical
  obtain ⟨d,sum,cap⟩ := cycle_projection_budget tree site station s actual
  refine ⟨d,sum,fun i => ?_⟩
  let P := available station s i
  let f (t : Finset (B i)) := t.map (putEdge (A:=A) i)
  let full := univ.image (fun j => s j ∩ privateEdges i)
  have nonempty : ∅ ∉ P.image f := by
    intro hz
    obtain ⟨t,ht,eq⟩ := mem_image.mp hz
    have path := (mem_filter.mp ht).2
    exact path.1.1.ne_empty (map_eq_empty.mp eq)
  have sub : insert ∅ (P.image f) ⊆ insert ∅ full := by
    apply insert_subset_insert
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    exact mem_image.mpr ⟨j,mem_univ _,(private_map (s j) i).symm⟩
  have bound := (card_le_card sub).trans (cap i)
  rw [card_insert_of_notMem nonempty,card_image_of_injective _ (map_injective _)] at bound
  exact bound

end
end DistinctCycleLengths.Stations
