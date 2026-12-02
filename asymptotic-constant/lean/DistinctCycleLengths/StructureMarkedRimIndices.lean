module
public import DistinctCycleLengths.RootedRigidMark
public import DistinctCycleLengths.StructureStationDetach

/-! Name the actual children of a marked rigid node by the rim and spoke
labels of its simple skeleton. The parent mark is excluded exactly once. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount NetworkBudget
open scoped Classical
variable {d n : ℕ} {G : Edges d n} {x y : Fin n} (D : MarkedRigid G x y) (v : Fin D.F.n)
def rimIndex : ApexLabels D.F.graph v ≃ Fin (d+1) :=
  (Equiv.ofBijective _ (labels_bijective D.F.graph v)).trans D.edge

def indexChild (i : ApexLabels D.F.graph v) (ne : rimIndex D v i≠0) := (rimIndex D v i).pred ne

theorem child_index (i : ApexLabels D.F.graph v) (ne : rimIndex D v i≠0) :
    D.child (indexChild D v i ne)=originalEdge D.F.graph v i := by
  unfold indexChild MarkedRigid.child
  rw [Fin.succ_pred]
  exact D.edge.symm_apply_apply _

theorem rim_index_incidence (e : ApexLabels D.F.graph v) : SameEnds
    (onEnds ((vertexLabel v).trans D.vertex) (RigidApex.skeleton (Deleted D.F.graph v) (apexSite D.F.graph v) e))
    (addClosingEdge G x y (rimIndex D v e)) := by
  have map := skeleton_incidence D.F.graph v e
  let a := originalEdge D.F.graph v e
  have endpoints : s((ends D.F.graph a).1,(ends D.F.graph a).2)=a.val := a.val.out_eq
  have eq : SameEnds (onEnds (vertexLabel v) (RigidApex.skeleton (Deleted D.F.graph v) (apexSite D.F.graph v) e)) (ends D.F.graph a) := Sym2.mk_eq_mk_iff.mp (map.trans endpoints.symm)
  have original := D.incidence a
  rcases eq with eq|eq <;> rcases original with h|h
  · exact Or.inl ((congrArg (onEnds D.vertex) eq).trans h)
  · exact Or.inr ((congrArg (onEnds D.vertex) eq).trans h)
  · exact Or.inr ((congrArg (onEnds D.vertex) eq).trans (congrArg Prod.swap h))
  · exact Or.inl ((congrArg (onEnds D.vertex) eq).trans (congrArg Prod.swap h))

def skeleton_child_embedding {A U : Type} (S : A→U×U) (edge : A↪ApexLabels D.F.graph v)
    (vertex : U↪Option (Off v))
    (ends : ∀a,SameEnds (onEnds vertex (S a)) (RigidApex.skeleton (Deleted D.F.graph v) (apexSite D.F.graph v) (edge a)))
    (nonmark : ∀a,rimIndex D v (edge a)≠0) : EndpointEmbedding S G := by
  let map (a : A) := indexChild D v (edge a) (nonmark a)
  have seq (a) : (map a).succ=rimIndex D v (edge a) := Fin.succ_pred ..
  let ei : A ↪ Fin d := ⟨map,fun a b eq => edge.injective ((rimIndex D v).injective ((seq a).symm.trans ((congrArg Fin.succ eq).trans (seq b))))⟩
  let vi := vertex.trans ((vertexLabel v).trans D.vertex).toEmbedding
  refine ⟨ei,vi,fun a => ?_⟩
  have h := rim_index_incidence D v (edge a)
  rw [←seq] at h
  change SameEnds _ (G (map a)) at h
  rcases ends a with eq|eq <;> rcases h with h|h
  · exact Or.inl ((congrArg (onEnds ((vertexLabel v).trans D.vertex)) eq).trans h)
  · exact Or.inr ((congrArg (onEnds ((vertexLabel v).trans D.vertex)) eq).trans h)
  · exact Or.inr ((congrArg (onEnds ((vertexLabel v).trans D.vertex)) eq).trans (congrArg Prod.swap h))
  · exact Or.inl ((congrArg (onEnds ((vertexLabel v).trans D.vertex)) eq).trans (congrArg Prod.swap h))

end DistinctCycleLengths.Structure
