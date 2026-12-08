module
public import DistinctCycleLengths.StructureCentroidBundle
public import DistinctCycleLengths.StructureRimCount

/-! On a three-vertex centroid each of the three possible unordered pairs
occurs. Deleting the third vertex forces an edge joining the surviving two. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees RigidApex Mesh Mesh.Subdivision
open scoped Classical

def triEdge (j : Fin 3) : Fin 3 × Fin 3 := if j=0 then (1,2) else if j=1 then (2,0) else (0,1)
def triTag (x y : Fin 3) : Fin 3 := if x≠0 ∧ y≠0 then 0 else if x≠1 ∧ y≠1 then 1 else 2

theorem triEdge_ne : ∀ j,(triEdge j).1≠(triEdge j).2 := by decide
theorem triEdge_avoids : ∀ j,(triEdge j).1≠j ∧ (triEdge j).2≠j := by decide
theorem triTag_ends : ∀ x y,x≠y → SameEnds (triEdge (triTag x y)) (x,y) := by unfold SameEnds; decide
theorem triTag_of_avoids : ∀ j x y,x≠y → x≠j → y≠j → triTag x y=j := by decide
theorem triEdge_pairs (i j : Fin 3) : 1≤(cyclePairs triEdge i j).card := by
  classical
  have cycle : Cycle triEdge univ := by
    apply (mem_cycles_iff triEdge univ).mp
    decide
  apply card_pos.mpr
  refine ⟨univ,?_⟩
  simpa [cyclePairs] using cycle

noncomputable section
variable {m n : ℕ} {G : Edges m n} (C : CentroidView G)
def triangleBundle (order : Fintype.card C.verts=3) : Bundling C.graph triEdge := by
  classical
  let j := Fintype.equivOfCardEq (α:=C.verts) (β:=Fin 3) (by simpa using order)
  let tag (e : C.edges) := triTag (j (C.graph e).1) (j (C.graph e).2)
  refine ⟨tag,?_,j.symm,?_⟩
  · intro t
    by_contra! absent
    let c (v : C.verts) := decide (j v=(triEdge t).1)
    let banned := j.symm t
    have surv (z : Fin 3) (h : z≠t) : j.symm z∈(univ : Finset C.verts) ∧ alive (some banned) (j.symm z) :=
      ⟨mem_univ _,by simpa [alive,banned] using h⟩
    have mono (e : C.edges) (_ : e∈(univ : Finset C.edges))
        (ha : (C.graph e).1∈(univ : Finset C.verts) ∧ alive (some banned) (C.graph e).1)
        (hb : (C.graph e).2∈(univ : Finset C.verts) ∧ alive (some banned) (C.graph e).2) :
        c (C.graph e).1=c (C.graph e).2 := by
      have safe (v : C.verts) (hv : alive (some banned) v) : j v≠t := fun he =>
        hv (congrArg some (j.eq_symm_apply.mpr he))
      exact (absent e (triTag_of_avoids t _ _ (j.injective.ne (C.noloop e)) (safe _ ha.2) (safe _ hb.2))).elim
    have h := (C.bico (some banned)).2 c mono _ (surv _ (triEdge_avoids t).1) _ (surv _ (triEdge_avoids t).2)
    simp [c,Ne.symm (triEdge_ne t)] at h
  · intro e
    rcases triTag_ends _ _ (j.injective.ne (C.noloop e)) with h|h
    · exact Or.inl (by simpa [onEnds,tag] using congrArg (onEnds j.symm) h)
    · apply Or.inr
      exact Prod.ext (by simpa [onEnds,tag] using congrArg (j.symm ∘ Prod.fst) h)
        (by simpa [onEnds,tag] using congrArg (j.symm ∘ Prod.snd) h)

end
end DistinctCycleLengths.Structure
