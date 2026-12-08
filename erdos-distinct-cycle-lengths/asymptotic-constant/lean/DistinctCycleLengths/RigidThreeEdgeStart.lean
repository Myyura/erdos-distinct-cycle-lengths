module
public import DistinctCycleLengths.RigidThreeEdgeSymmetry

/-! After deleting one end of the third marked edge the other two still
have two disjoint rails, by two-connectivity of the remaining graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset
open scoped Classical
variable {X : Type*} {G : SimpleGraph X}

theorem missing_vertex [Fintype X] [DecidableEq X] (conn : VertexConnectivity G 3) (z a b c d : X)
    (left : G.Adj a b) (right : G.Adj c d) (za : a≠z) (zb : b≠z) (zc : c≠z) (zd : d≠z) :
    ∃ R : Rails G s(a,b) s(c,d),z∉support R.top ∪ support R.bottom := by
  classical
  let D := G.induce (Off z)
  let ae : Off z := ⟨a,za⟩
  let be : Off z := ⟨b,zb⟩
  let ce : Off z := ⟨c,zc⟩
  let de : Off z := ⟨d,zd⟩
  let e : D.edgeSet := ⟨s(ae,be),left⟩
  let f : D.edgeSet := ⟨s(ce,de),right⟩
  obtain ⟨S⟩ := rails_of_connectivity (vertexConnectivity_delete G conn z) e f
  let j := SimpleGraph.Embedding.induce (G:=G) (Off z)
  let p := S.top.mapEmbedding j
  let q := S.bottom.mapEmbedding j
  have sm {u v : Off z} (w : D.Path u v) (r : X) :
      r∈support (w.mapEmbedding j) ↔ ∃ s∈support w,s.val=r := by
    change r∈(w.val.map j.toHom).support ↔ _
    rw [Walk.support_map]
    exact List.mem_map
  have ds : Disjoint (support p) (support q) := by
    apply Set.disjoint_left.mpr
    intro v hv hq
    obtain ⟨u,hu,eq⟩ := (sm _ _).mp hv
    obtain ⟨w,hw,ww⟩ := (sm _ _).mp hq
    exact Set.disjoint_left.mp S.disjoint hu ((Subtype.ext (eq.trans ww.symm)).symm ▸ hw)
  let R : Rails G s(a,b) s(c,d) := ⟨_,_,_,_,p,q,ds,S.left,S.right,
    congrArg (Sym2.map Subtype.val) S.leftEdge,congrArg (Sym2.map Subtype.val) S.rightEdge⟩
  refine ⟨R,?_⟩
  rintro (h|h)
  · obtain ⟨w,_,eq⟩ := (sm _ _).mp h; exact w.property eq
  · obtain ⟨w,_,eq⟩ := (sm _ _).mp h; exact w.property eq

def Apart (e f : Sym2 X) := ∀ z,z∈e → z∉f
theorem Apart.symm {e f : Sym2 X} (h : Apart e f) : Apart f e := fun z a b => h z b a

structure Independent (e f g : Sym2 X) : Prop where
  ef : Apart e f
  eg : Apart e g
  fg : Apart f g
namespace Independent
variable {e f g : Sym2 X} (I : Independent e f g)
include I in
theorem swapLeft : Independent f e g := ⟨I.ef.symm,I.fg,I.eg⟩
include I in
theorem swapRight : Independent e g f := ⟨I.eg,I.ef,I.fg.symm⟩
end Independent

variable {e f : Sym2 X} (R : Rails G e f)
theorem first_mem : R.a∈e := Eq.mp (congrArg (fun t : Sym2 X => R.a∈t) R.leftEdge) (Sym2.mem_mk_left ..)
theorem second_mem : R.b∈e := Eq.mp (congrArg (fun t : Sym2 X => R.b∈t) R.leftEdge) (Sym2.mem_mk_right ..)
theorem third_mem : R.c∈f := Eq.mp (congrArg (fun t : Sym2 X => R.c∈t) R.rightEdge) (Sym2.mem_mk_left ..)
theorem fourth_mem : R.d∈f := Eq.mp (congrArg (fun t : Sym2 X => R.d∈t) R.rightEdge) (Sym2.mem_mk_right ..)

end DistinctCycleLengths.RigidApex.ThreeEdges
