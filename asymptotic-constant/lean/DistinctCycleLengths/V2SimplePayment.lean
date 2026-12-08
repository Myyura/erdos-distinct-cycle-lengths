module
public import DistinctCycleLengths.V2ElementaryPayment
public import DistinctCycleLengths.V2ThreeCutKernelReduction

/-! Complete skeleton on three vertices and one-loop blocks as leaf payments. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees SimpleGraph
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def graphRelabelling {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Relabelling (ends G) (ends H) :=
  ⟨e.mapEdgeSet,e.toEquiv,fun a => Sym2.mk_eq_mk_iff.mp
    ((congrArg (Sym2.map e) a.val.out_eq).trans (e.mapEdgeSet a).val.out_eq.symm)⟩

private def composePresentation {E V F U A B : Type} {g : E → V × V} {h : F → U × U} {q : A → B × B}
    (L : Relabelling g h) (R : Relabelling h q) : Relabelling g q where
  edge := L.edge.trans R.edge
  vert := L.vert.trans R.vert
  incidence e := by
    have le := Sym2.mk_eq_mk_iff.mpr (L.incidence e)
    have re := Sym2.mk_eq_mk_iff.mpr (R.incidence (L.edge e))
    exact Sym2.mk_eq_mk_iff.mp ((congrArg (Sym2.map R.vert) le).trans re)

theorem triangle_presentation {E V : Type} [Fintype E] [Fintype V] (g : E → V × V)
    (v : Fintype.card V=3) (nl : ∀ e,(g e).1≠(g e).2) (simple : Function.Injective (edgeTag g))
    (complete : underlying g=⊤) : Nonempty (Relabelling triangle g) := by
  obtain ⟨original⟩ := simple_relabelling nl simple
  have tn : ∀ e,(triangle e).1 ≠ (triangle e).2 := by decide
  have ti : Function.Injective (edgeTag triangle) := by decide
  obtain ⟨tri⟩ := simple_relabelling tn ti
  let vert := (Fintype.equivFinOfCardEq v).symm
  have adj : ∀ i j : Fin 3, i≠j → (underlying triangle).Adj i j := by
    intro i j ne
    change i ≠ j ∧ ∃ b, SameEnds (i,j) (triangle b)
    refine ⟨ne,?_⟩
    unfold SameEnds
    revert ne j i
    decide
  let iso : underlying triangle ≃g underlying g := {
    toEquiv := vert
    map_rel_iff' := by
      intro a b
      rw [complete]
      exact ⟨fun h => adj _ _ (fun e => h (congrArg vert e)),fun h => vert.injective.ne h.1⟩ }
  exact ⟨composePresentation (composePresentation tri (graphRelabelling iso)) original.symm⟩

theorem complete_three {E V : Type} [Fintype E] [Fintype V] (g : E → V × V)
    (v : Fintype.card V=3) (nl : ∀ e,(g e).1≠(g e).2) (simple : Function.Injective (edgeTag g))
    (complete : underlying g=⊤) (μ : Fin 2 → ℝ) (prob : ∑ s,μ s=1) {A : (Fin 2 → Label) → Prop}
    (allow : A singleLabel) : Coverage g μ A := by
  obtain ⟨L⟩ := triangle_presentation g v nl simple complete
  exact L.coverage (triangle_payment μ prob allow)

theorem singleton_loop (g : Edges 1 1) (μ : Fin 2 → ℝ) (prob : ∑ s,μ s=1)
    {A : (Fin 2 → Label) → Prop} (allow : A singleLabel) : Coverage g μ A := by
  have eq : g=fun _ => ((0,0):Fin 1 × Fin 1) := Subsingleton.elim ..
  rw [eq]
  apply one_cycle _ _ (by simp) μ prob allow
  apply (abstract_circuit_iff ..).mpr
  apply (mem_cycles_iff ..).mp
  decide

end
end DistinctCycleLengths.V2.TwoState
