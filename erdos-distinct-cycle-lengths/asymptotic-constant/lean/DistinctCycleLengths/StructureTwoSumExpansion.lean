module
public import DistinctCycleLengths.StructureTwoSumNetworks

/-! Rebuilding a proper two-sum as an actual network expansion. The
virtual edge carries the entire opposite side; every other skeleton edge
carries its single original edge. The resulting graph is isomorphic
to the input with its original labelled incidences. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure.TwoSplit
open Finset RigidApex TwoTrees
open scoped Classical
universe u v
variable {E : Type u} {V : Type v} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {G : E → V × V} (D : TwoSplit G)

def EdgeFiber : Option ↥D.left.edges → Type u
  | none => ↥D.right.edges
  | some _ => PUnit

def InnerFiber : Option ↥D.left.edges → Type v
  | none => {z : V // z ∉ D.left.verts}
  | some _ => PEmpty

def decodeEdge : Private D.EdgeFiber → E
  | ⟨none,e⟩ => e.val
  | ⟨some e,_⟩ => e.val

def decodeVertex : (↥D.left.verts ⊕ Private D.InnerFiber) → V
  | .inl x => x.val
  | .inr ⟨none,y⟩ => y.val
  | .inr ⟨some _,y⟩ => nomatch y

theorem edge_bijective : Function.Bijective D.decodeEdge := by
  constructor
  · rintro ⟨i,e⟩ ⟨j,f⟩ eq
    cases i <;> cases j
    · congr 1
      exact Subtype.ext eq
    · rename_i j
      change e.val=j.val at eq
      exact ((disjoint_left.mp D.disjoint) j.property (eq ▸ e.property)).elim
    · rename_i i
      change i.val=f.val at eq
      exact ((disjoint_left.mp D.disjoint) i.property (eq ▸ f.property)).elim
    · rename_i i j
      have ij : i=j := Subtype.ext eq
      subst j
      have : e=f := (inferInstance : Subsingleton PUnit).elim _ _
      subst f; rfl
  · intro e
    have Q : e ∈ D.left.edges ∪ D.right.edges := D.edgeCover ▸ mem_univ _
    rcases mem_union.mp Q with h|h
    · exact ⟨⟨some ⟨e,h⟩,PUnit.unit⟩,rfl⟩
    · exact ⟨⟨none,⟨e,h⟩⟩,rfl⟩

theorem vertex_bijective : Function.Bijective D.decodeVertex := by
  constructor
  · intro x y eq
    rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩
    · exact congrArg Sum.inl (Subtype.ext eq)
    · cases j with
      | none => change x.val=y.val at eq; exact (y.property (eq ▸ x.property)).elim
      | some _ => exact nomatch y
    · cases i with
      | none => change x.val=y.val at eq; exact (x.property (eq ▸ y.property)).elim
      | some _ => exact nomatch x
    · cases i with
      | some _ => exact nomatch x
      | none =>
        cases j with
        | some _ => exact nomatch y
        | none => exact congrArg (fun w : {z : V // z ∉ D.left.verts} => (Sum.inr (Sigma.mk (β := D.InnerFiber) none w) : ↥D.left.verts ⊕ Private D.InnerFiber)) (Subtype.ext eq)
  · intro x
    by_cases h : x ∈ D.left.verts
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · exact ⟨.inr ⟨none,⟨x,h⟩⟩,rfl⟩

def rightPort (x : ↥D.right.verts) : External (D.InnerFiber none) :=
  if h : x.val ∈ D.left.verts then .inl (decide (x.val ≠ D.a)) else .inr ⟨x.val,h⟩

def networks : (i : Option ↥D.left.edges) → D.EdgeFiber i → External (D.InnerFiber i) × External (D.InnerFiber i)
  | none,e => onEnds D.rightPort (D.right.ends e)
  | some _,_ => (.inl false,.inl true)

theorem decode_port (x : ↥D.right.verts) :
    D.decodeVertex (port D.leftEnds none (D.rightPort x)) = x.val := by
  by_cases h : x.val ∈ D.left.verts
  · have sh : x.val ∈ D.left.verts ∩ D.right.verts := mem_inter.mpr ⟨h,x.property⟩
    rw [D.shared] at sh
    rcases mem_insert.mp sh with eq|eq
    · simp only [rightPort,h,dite_true]
      simp [eq,port,decodeVertex,leftEnds,augment]
    · have xb := mem_singleton.mp eq
      simp only [rightPort,h,dite_true]
      simp [xb,D.distinct.symm,port,decodeVertex,leftEnds,augment]
  · simp [rightPort,h,port,decodeVertex]

theorem rebuild (e : Private D.EdgeFiber) :
    onEnds D.decodeVertex (expand D.leftEnds D.networks e) = G (D.decodeEdge e) := by
  obtain ⟨i,e⟩ := e
  cases i with
  | none => exact Prod.ext (D.decode_port (D.right.ends e).1) (D.decode_port (D.right.ends e).2)
  | some _ => rfl

end DistinctCycleLengths.Structure.TwoSplit
