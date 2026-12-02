module
public import DistinctCycleLengths.StructureComposeValidity

/-! The fibres at a two-sum split are valid marked two-terminal
networks. This includes the whole opposite side on the new virtual edge. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure.TwoSplit
open Finset RigidApex TwoTrees Mesh.Subdivision
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {g : E → V × V} (D : TwoSplit g)

instance (i : Option ↥D.left.edges) : Fintype (D.EdgeFiber i) :=
  match i with | none => inferInstanceAs (Fintype ↥D.right.edges) | some _ => inferInstanceAs (Fintype PUnit)
instance (i : Option ↥D.left.edges) : Fintype (D.InnerFiber i) :=
  match i with
  | none => inferInstanceAs (Fintype {x : V // x ∉ D.left.verts})
  | some _ => inferInstanceAs (Fintype PEmpty)

def asExpansion : EndpointIso (expand D.leftEnds D.networks) g :=
  ⟨Equiv.ofBijective _ D.edge_bijective,Equiv.ofBijective _ D.vertex_bijective,D.rebuild⟩

theorem ports_match : D.rightPort D.flip.port₁=.inl false ∧ D.rightPort D.flip.port₂=.inl true := by
  have a : D.a ∈ D.left.verts := D.port₁.property
  have b : D.b ∈ D.left.verts := D.port₂.property
  simp [rightPort,port₁,port₂,flip,a,b,D.distinct.symm]

theorem port_bijective : Function.Bijective D.rightPort := by
  constructor
  · intro x y eq
    exact Subtype.ext ((D.decode_port x).symm.trans
      ((congrArg (fun z => D.decodeVertex (port D.leftEnds none z)) eq).trans (D.decode_port y)))
  · rintro (b|w)
    · cases b
      · exact ⟨D.flip.port₁,D.ports_match.1⟩
      · exact ⟨D.flip.port₂,D.ports_match.2⟩
    · have cov : w.val ∈ D.left.verts ∪ D.right.verts := D.cover ▸ mem_univ _
      exact ⟨⟨w.val,(mem_union.mp cov).resolve_left w.property⟩,by simp [rightPort,w.property]; rfl⟩

def asNetwork : EndpointIso D.right.ends (D.networks none) :=
  ⟨Equiv.refl _,Equiv.ofBijective _ D.port_bijective,fun _ => rfl⟩

theorem network_whole (hg : BiconnectedOn g univ univ) (i : Option ↥D.left.edges) : Whole (D.networks i) := by
  cases i with
  | none => exact D.asNetwork.whole (D.flip.left_whole hg)
  | some _ => exact unit_whole

theorem network_closed (hg : BiconnectedOn g univ univ) (i : Option ↥D.left.edges) :
    BiconnectedOn (markedClosure (D.networks i) (.inl false) (.inl true)) univ univ := by
  cases i with
  | none =>
    have tr := (D.asNetwork.mark D.flip.port₁ D.flip.port₂).bi
    have init : BiconnectedOn (markedClosure D.right.ends D.flip.port₁ D.flip.port₂) univ univ := by
      have eq : markedClosure D.right.ends D.flip.port₁ D.flip.port₂ = D.rightEnds := by funext e; cases e <;> rfl
      exact eq ▸ (D.children hg).2
    have h := tr init
    change BiconnectedOn (markedClosure _ (D.rightPort D.flip.port₁) (D.rightPort D.flip.port₂)) _ _ at h
    rwa [D.ports_match.1,D.ports_match.2] at h
  | some _ => exact unit_closed

theorem fiber_loopless (nl : ∀ e,(g e).1 ≠ (g e).2) (i : Option ↥D.left.edges) (e : D.EdgeFiber i) :
    (D.networks i e).1 ≠ (D.networks i e).2 := by
  cases i with
  | none => exact D.port_bijective.1.ne (fun eq => nl e.val (congrArg Subtype.val eq))
  | some _ => exact Sum.inl_injective.ne (by decide : false≠true)

theorem skeleton_loopless (nl : ∀ e,(g e).1 ≠ (g e).2) (e : Option ↥D.left.edges) :
    (D.leftEnds e).1 ≠ (D.leftEnds e).2 := by
  cases e with
  | none => exact fun eq => D.distinct (congrArg Subtype.val eq)
  | some i => exact fun eq => nl i.val (congrArg Subtype.val eq)

end DistinctCycleLengths.Structure.TwoSplit
