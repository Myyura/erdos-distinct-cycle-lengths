module
public import DistinctCycleLengths.StructureParallelGroups
public import DistinctCycleLengths.RigidCount

/-! Relabelling the underlying simple graph and identifying parallel-edge
fibres over its apex-deleted skeleton. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph RigidApex TwoTrees Mesh
open scoped Classical
variable {V X : Type*} [Fintype V] [Fintype X]

theorem connectivity_comap_equiv (K : SimpleGraph V) (i : V ≃ X) {d : ℕ} (h : VertexConnectivity K d) :
    VertexConnectivity (K.comap i.symm) d := by
  classical
  refine ⟨(Fintype.card_congr i) ▸ h.1,?_⟩
  intro R sz c agree x hx y hy
  let R' := R.map i.symm.toEmbedding
  have mem (a : V) : a ∈ R' ↔ i a ∈ R := by
    constructor
    · intro ha
      obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
      simpa using hz
    · intro ha
      exact mem_map.mpr ⟨i a,ha,i.symm_apply_apply a⟩
  have good (a : V) (ha : a ∉ R') (b : V) (hb : b ∉ R') (adj : K.Adj a b) : c (i a)=c (i b) := by
    apply agree _ (fun f => ha ((mem _).mpr f)) _ (fun f => hb ((mem _).mpr f))
    simpa using adj
  obtain ⟨x,rfl⟩ := i.surjective x
  obtain ⟨y,rfl⟩ := i.surjective y
  exact h.2 R' (by simpa [R'] using sz) (c ∘ i) good x (fun e => hx ((mem _).mp e)) y (fun e => hy ((mem _).mp e))

variable {m n : ℕ} {G : Edges m n} (C : CentroidView G)
def centerGraph : SimpleGraph (Fin (Fintype.card C.verts)) := (underlying C.graph).comap (Fintype.equivFin C.verts).symm

def simpleCenter (h : VertexConnectivity (underlying C.graph) 3) : Skeleton :=
  ⟨_,centerGraph C,connectivity_comap_equiv _ _ h⟩

def simpleTag (a : C.edges) : (centerGraph C).edgeSet :=
  let j := Fintype.equivFin C.verts
  ⟨s(j (C.graph a).1,j (C.graph a).2),by
    change (underlying C.graph).Adj (j.symm (j (C.graph a).1)) (j.symm (j (C.graph a).2))
    simp only [Equiv.symm_apply_apply]
    exact ⟨C.noloop a,a,Or.inl rfl⟩⟩

theorem tags_surjective : Function.Surjective (simpleTag C) := by
  intro e
  let j := Fintype.equivFin C.verts
  let x := e.val.out.1
  let y := e.val.out.2
  have eq : s(x,y)=e.val := e.val.out_eq
  have ep : (centerGraph C).Adj x y := by
    change s(x,y) ∈ (centerGraph C).edgeSet
    rw [eq]; exact e.property
  obtain ⟨_,a,ha⟩ := ep
  refine ⟨a,Subtype.ext ?_⟩
  change s(j (C.graph a).1,j (C.graph a).2)=e.val
  rw [←eq]
  rcases ha with h|h
  · exact Sym2.eq_iff.mpr (Or.inl ⟨j.eq_symm_apply.mp (congrArg Prod.fst h).symm,
      j.eq_symm_apply.mp (congrArg Prod.snd h).symm⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨j.eq_symm_apply.mp (congrArg Prod.snd h).symm,
      j.eq_symm_apply.mp (congrArg Prod.fst h).symm⟩)

def rimBundle (v : Fin (Fintype.card C.verts)) :
    Bundling C.graph (skeleton (Deleted (centerGraph C) v) (apexSite (centerGraph C) v)) where
  tag := fun a => (Equiv.ofBijective _ (labels_bijective (centerGraph C) v)).symm (simpleTag C a)
  onto := (Equiv.ofBijective _ (labels_bijective (centerGraph C) v)).symm.surjective.comp (tags_surjective C)
  vert := (vertexLabel v).trans (Fintype.equivFin C.verts).symm
  ends a := by
    let edge := Equiv.ofBijective _ (labels_bijective (centerGraph C) v)
    let i := edge.symm (simpleTag C a)
    have z := skeleton_incidence (centerGraph C) v i
    have eq : originalEdge (centerGraph C) v i = simpleTag C a := edge.apply_symm_apply _
    rw [eq] at z
    have zz := congrArg (Sym2.map (Fintype.equivFin C.verts).symm) z
    apply Sym2.mk_eq_mk_iff.mp
    simpa [i,edge,simpleTag,onEnds] using zz

end DistinctCycleLengths.Structure
