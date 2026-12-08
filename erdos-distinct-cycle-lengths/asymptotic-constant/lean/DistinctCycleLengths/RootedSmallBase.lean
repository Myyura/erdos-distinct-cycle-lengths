module
public import DistinctCycleLengths.RootedSimpleBase
public import DistinctCycleLengths.StructureTriangleBundle

/-! A two-vertex base is parallel. A three-vertex base has three nonempty
parallel classes, and its simple skeleton with one mark removed is a
two-edge series path. -/
@[expose] public section
namespace DistinctCycleLengths.NetworkBudget
open Finset Structure RigidApex TwoTrees Mesh Mesh.Subdivision
noncomputable section

theorem triangle_without_path : ∀ t : Fin 3,
    PathSet (without triEdge t) (triEdge t).1 (triEdge t).2 univ := by
  intro t
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · unfold Finset.Nonempty
    revert t
    decide
  · simp only [mem_univ,true_implies]
    revert t
    unfold without triEdge
    decide
  · revert t
    decide
  · revert t
    decide
  · revert t
    decide

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] (g : I→V×V)
variable (nl : ∀i,(g i).1≠(g i).2)

def triangleBunch (big : Fintype.card V=3) (complete : underlying g=⊤) : Bundling g triEdge := by
  let f := Fintype.equivOfCardEq (α:=V) (β:=Fin 3) (by simpa using big)
  let tag i := triTag (f (g i).1) (f (g i).2)
  refine ⟨tag,?_,f.symm,?_⟩
  · intro j
    let a := (triEdge j).1
    let b := (triEdge j).2
    have adj : (underlying g).Adj (f.symm a) (f.symm b) := by
      rw [complete]
      exact f.symm.injective.ne (triEdge_ne j)
    obtain ⟨_,i,h⟩ := adj
    obtain ⟨ha,hb⟩ := triEdge_avoids j
    refine ⟨i,triTag_of_avoids j _ _ (f.injective.ne (nl i)) ?_ ?_⟩
    · rcases h with p|p
      · exact (f.eq_symm_apply.mp (congrArg Prod.fst p).symm) ▸ ha
      · exact (f.eq_symm_apply.mp (congrArg Prod.snd p).symm) ▸ hb
    · rcases h with p|p
      · exact (f.eq_symm_apply.mp (congrArg Prod.snd p).symm) ▸ hb
      · exact (f.eq_symm_apply.mp (congrArg Prod.fst p).symm) ▸ ha
  · intro i
    rcases triTag_ends _ _ (f.injective.ne (nl i)) with h|h
    · exact Or.inl (by simpa [onEnds,tag] using congrArg (onEnds f.symm) h)
    · exact Or.inr (Prod.ext (by simpa [onEnds,tag] using congrArg (f.symm ∘ Prod.fst) h)
        (by simpa [onEnds,tag] using congrArg (f.symm ∘ Prod.snd) h))

include nl in
theorem small_hole_rule (bi : BiconnectedOn g univ univ) (lo : Fintype.card V≤3)
    (complete : underlying g=⊤) : HoleRule g := by
  by_cases par : Fintype.card V≤2
  · exact parallel_rule nl bi par
  · exact simple_bundle_rule (triangleBunch g nl (by omega) complete) bi triEdge_ne (by decide)
      (fun t => ⟨Presented.series (triangle_without_path t)⟩)

end
end DistinctCycleLengths.NetworkBudget
