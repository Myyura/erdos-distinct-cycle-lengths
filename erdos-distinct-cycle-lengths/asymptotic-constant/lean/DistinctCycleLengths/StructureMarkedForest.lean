module
public import DistinctCycleLengths.StructureRigidLayout
public import DistinctCycleLengths.StructureRigidProvenance

/-! A marked rigid skeleton with a forest of usable base edges and its
small surviving spokes. Each component has its own private edge labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {P : Type} {d n : ℕ} {G : Edges d n} {x y : Fin n} (D : MarkedRigid G x y)
variable (v : Fin D.F.n) (N : P→Network) (idx : Fin d→P) (K : ℕ)

/-- Choose only non-marked, rank-zero base edges. A chosen spoke is a
whole child whose rank is at most the owner cutoff. -/
structure MarkedForest where
  F : SimpleGraph (Off v)
  sub : F≤Deleted D.F.graph v
  acyclic : F.IsAcyclic
  light : Finset (D.F.graph.neighborSet v)
  baseGood : ∀ e : F.edgeSet,∃ j : Fin d,
    rimIndex D v (.inl ⟨e.val,edgeSet_mono sub e.property⟩)=j.succ ∧ (N (idx j)).rank=0
  spokeGood : ∀ i∈light,∃ j : Fin d,rimIndex D v (.inr i)=j.succ ∧ (N (idx j)).rank≤K

variable {D v N idx K}
namespace MarkedForest
variable (M : MarkedForest D v N idx K)
def spoke (i : ↥M.light) : Fin d := (M.spokeGood i.val i.property).choose

theorem spoke_eq (i : ↥M.light) : rimIndex D v (.inr i.val)=(M.spoke i).succ :=
  (M.spokeGood i.val i.property).choose_spec.1
theorem spoke_small (i : ↥M.light) : (N (idx (M.spoke i))).rank≤K :=
  (M.spokeGood i.val i.property).choose_spec.2
theorem spoke_injective : Function.Injective M.spoke := by
  intro a b eq
  exact Subtype.ext (Sum.inr.inj ((rimIndex D v).injective ((M.spoke_eq a).trans ((congrArg Fin.succ eq).trans (M.spoke_eq b).symm))))
def attached := (univ : Finset ↥M.light).image M.spoke
def detached := univ.filter (fun i => 0<(N (idx i)).rank ∧ i∉M.attached)
def siteOwner (fallback : P) (i : D.F.graph.neighborSet v) : P :=
  if h : i∈M.light then idx (M.spoke ⟨i,h⟩) else fallback

def spine (fallback : P) (c : M.F.ConnectedComponent) :=
  componentSpine M.F (apexSite D.F.graph v) M.light (M.siteOwner fallback) M.acyclic c
def raw (fallback : P) (c : M.F.ConnectedComponent) :=
  componentRim (Deleted D.F.graph v) M.F M.sub (apexSite D.F.graph v) M.light (M.siteOwner fallback) M.acyclic c

theorem base_exists (c : M.F.ConnectedComponent) (a : c.toSimpleGraph.edgeSet) :
    ∃ j : Fin d,rimIndex D v (.inl (componentEdge _ _ M.sub c a))=j.succ ∧ (N (idx j)).rank=0 := by
  let e := componentEdge M.F M.F le_rfl c a
  exact M.baseGood e

theorem nonmark (fallback : P) (c : M.F.ConnectedComponent) (e) : rimIndex D v ((M.raw fallback c).edge e)≠0 := by
  rcases e with a|i
  · obtain ⟨j,h,_⟩ := M.base_exists c a
    exact h ▸ Fin.succ_ne_zero j
  · exact (M.spoke_eq ⟨i.val,i.property.1⟩) ▸ Fin.succ_ne_zero _

def embedding (fallback : P) (c : M.F.ConnectedComponent) : EndpointEmbedding (M.spine fallback c).skeleton G :=
  skeleton_child_embedding D v _ (M.raw fallback c).edge (M.raw fallback c).vertex
    (M.raw fallback c).incidence (M.nonmark fallback c)

theorem embedding_eq (fallback : P) (c : M.F.ConnectedComponent) (e) :
    ((M.embedding fallback c).edge e).succ=rimIndex D v ((M.raw fallback c).edge e) := Fin.succ_pred _ (M.nonmark fallback c e)

theorem embedding_spoke (fallback : P) (c : M.F.ConnectedComponent) (i : (M.spine fallback c).I) :
    (M.embedding fallback c).edge (.inr i)=M.spoke ⟨i.val,i.property.1⟩ := by
  apply Fin.succ_injective
  exact (M.embedding_eq fallback c _).trans (M.spoke_eq ⟨i.val,i.property.1⟩)

theorem embedding_base (fallback : P) (c : M.F.ConnectedComponent) (a : (M.spine fallback c).A) :
    (N (idx ((M.embedding fallback c).edge (.inl a)))).rank=0 := by
  obtain ⟨j,eq,zero⟩ := M.base_exists c a
  have same := Fin.succ_injective _ ((M.embedding_eq fallback c (.inl a)).trans eq)
  exact same.symm ▸ zero

theorem owner_eq (fallback : P) (c : M.F.ConnectedComponent) (i : (M.spine fallback c).I) :
    (M.spine fallback c).owner i=idx ((M.embedding fallback c).edge (.inr i)) := by
  rw [M.embedding_spoke]
  simp [spine,componentSpine,siteOwner,i.property.1]

end MarkedForest
end DistinctCycleLengths.Structure
