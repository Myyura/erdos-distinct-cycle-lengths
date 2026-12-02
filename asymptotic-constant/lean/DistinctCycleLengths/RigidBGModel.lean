module
public import DistinctCycleLengths.RigidBridgePaths
public import DistinctCycleLengths.RigidPathExistence
public import DistinctCycleLengths.MeshSubdivisionGraph

/-! Subdivisions of rigid multigraphs drawn with actual vertices and edges
of the host. A long link has an open ear escaping its entire parallel class,
as in Schmidt's prescribed-subdivision construction. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

structure LinkModel (F : Skeleton) where
  verts : Type
  links : Type
  [vfin : Fintype verts]
  [efin : Fintype links]
  graph : links → verts × verts
  noloop : ∀ i,(graph i).1≠(graph i).2
  rigid : VertexConnectivity (underlying graph) 3
  inner : links → ℕ
  vertex : Node verts inner ↪ Fin F.n
  edge : Seg inner ↪ F.Edge
  incidence : ∀ s, let p := segments graph inner s
    s(vertex p.1,vertex p.2)=(edge s).val

attribute [instance] LinkModel.vfin LinkModel.efin
namespace LinkModel
variable {F : Skeleton} (M : LinkModel F)
abbrev Node := Mesh.Subdivision.Node M.verts M.inner
abbrev label (i : M.links) := s((M.graph i).1,(M.graph i).2)

def inLink (q : Sym2 M.verts) : M.Node → Prop
  | .inl _ => False
  | .inr ⟨i,_⟩ => M.label i=q

def away (q : Sym2 M.verts) : M.Node → Prop
  | .inl z => z∉q
  | .inr ⟨i,_⟩ => M.label i≠q

theorem long_ear (i : M.links) (long : 0<M.inner i) :
    ∃ p q : M.Node, M.inLink (M.label i) p ∧ M.away (M.label i) q ∧
      ∃ w : F.graph.Walk (M.vertex p) (M.vertex q),w.IsPath ∧
        ∀ t : M.Node,M.vertex t∈w.support → t=p ∨ t=q := by
  classical
  let a := (M.graph i).1
  let b := (M.graph i).2
  let r : Finset (Fin F.n) := {M.vertex (.inl a),M.vertex (.inl b)}
  have few : r.card<3 := by
    have h := card_insert_le (M.vertex (.inl a)) ({M.vertex (.inl b)}:Finset (Fin F.n))
    simp only [card_singleton] at h;change _<3;exact Nat.lt_succ_of_le h
  let A := M.vertex '' {t | M.inLink (M.label i) t}
  let B := M.vertex '' {t | M.away (M.label i) t}
  have one : (A\(r:Set (Fin F.n))).Nonempty := by
    let z : M.Node := .inr ⟨i,⟨0,long⟩⟩
    exact ⟨M.vertex z,⟨z,rfl,rfl⟩,by simp [r,z,M.vertex.injective.eq_iff]⟩
  have other : (B\(r:Set (Fin F.n))).Nonempty := by
    have more : ({a,b}:Finset M.verts).card < (univ:Finset M.verts).card := by
      rw [card_univ];have := card_insert_le a ({b}:Finset M.verts)
      simp only [card_singleton] at this;have := M.rigid.1;omega
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card more
    have zz : z≠a ∧ z≠b := by simpa using hz
    exact ⟨M.vertex (.inl z),⟨.inl z,by simpa [away,label,a,b,Sym2.mem_iff] using zz,rfl⟩,
      by simp [r,M.vertex.injective.eq_iff,zz.1,zz.2]⟩
  obtain ⟨x,⟨p,hp,rfl⟩,y,⟨q,hq,rfl⟩,w,path,out,only⟩ := ear_avoiding F.graph F.rigid r few A B one other
  refine ⟨p,q,hp,hq,w,path,?_⟩
  intro t onw
  have free := out _ onw
  have eq := only _ onw
  rcases t with z|⟨k,l⟩
  · have zz : z≠a ∧ z≠b := by simpa [r,M.vertex.injective.eq_iff] using free
    apply Or.inr;apply M.vertex.injective;apply eq.2
    exact ⟨.inl z,by simpa [away,label,a,b,Sym2.mem_iff] using zz,rfl⟩
  · by_cases same : M.label k=M.label i
    · exact Or.inl (M.vertex.injective (eq.1 ⟨_,same,rfl⟩))
    · exact Or.inr (M.vertex.injective (eq.2 ⟨_,same,rfl⟩))

end LinkModel
end DistinctCycleLengths.RigidApex
