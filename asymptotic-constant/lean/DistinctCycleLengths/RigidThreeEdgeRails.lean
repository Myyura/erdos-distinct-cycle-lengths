module
public import DistinctCycleLengths.RigidMenger
public import DistinctCycleLengths.RigidWalkCircuit

/-! Two paths running between the ends of two marked edges. The marks
join their starts and their finishes. Menger supplies both paths with
disjoint vertex supports, even when the ambient graph is only two-connected. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.ThreeEdges
open SimpleGraph Finset HadwigerLean
open scoped Classical
variable {X : Type*} {G : SimpleGraph X} {u v w x : X}

def support (p : G.Path u v) : Set X := {z | z∈p.val.support}

theorem join_at (p : G.Walk u v) (q : G.Walk v w) (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ z,z∈p.support → z∈q.support → z=v) : (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append]
  apply hp.support_nodup.append hq.support_nodup.tail
  intro z hz hqz
  have mem : z∈q.support := List.mem_of_mem_tail hqz
  obtain rfl := meet z hz mem
  have h := hq.support_nodup
  rw [← q.cons_tail_support,List.nodup_cons] at h
  exact h.1 hqz

structure Rails (G : SimpleGraph X) (e f : Sym2 X) where
  a : X
  b : X
  c : X
  d : X
  top : G.Path a c
  bottom : G.Path b d
  disjoint : Disjoint (support top) (support bottom)
  left : G.Adj a b
  right : G.Adj c d
  leftEdge : s(a,b)=e
  rightEdge : s(c,d)=f

namespace Rails
variable {e f : Sym2 X} (R : Rails G e f)

def flipSide : Rails G e f :=
  ⟨R.b,R.a,R.d,R.c,R.bottom,R.top,R.disjoint.symm,R.left.symm,R.right.symm,
    (Sym2.eq_swap ..).trans R.leftEdge,(Sym2.eq_swap ..).trans R.rightEdge⟩

def flipEnd : Rails G f e :=
  ⟨R.c,R.d,R.a,R.b,⟨_,R.top.property.reverse⟩,⟨_,R.bottom.property.reverse⟩,
    by simpa [support] using R.disjoint,R.right,R.left,R.rightEdge,R.leftEdge⟩

def around : G.Walk R.a R.a := .cons R.left (R.bottom.val.append (.cons R.right.symm R.top.val.reverse))

theorem around_cycle (ne : e≠f) : R.around.IsCycle := by
  have dis := Set.disjoint_left.mp R.disjoint
  let p := R.bottom.val.append (.cons R.right.symm R.top.val.reverse)
  have hpath : p.IsPath := by
    rw [Walk.isPath_def]
    have eq : p.support=R.bottom.val.support ++ R.top.val.reverse.support := by simp [p,Walk.support_append]
    rw [eq]
    apply R.bottom.property.support_nodup.append R.top.property.reverse.support_nodup
    intro z b t
    exact dis (show z ∈ support R.top by simpa [support] using t) b
  apply (Walk.cons_isCycle_iff _ _).mpr ⟨hpath,?_⟩
  intro present
  have mem := present
  change s(R.a,R.b)∈p.edges at mem
  simp only [p,Walk.edges_append,List.mem_append,Walk.edges_cons,List.mem_cons,Walk.edges_reverse,List.mem_reverse] at mem
  rcases mem with bot|cross|top
  · exact dis R.top.val.start_mem_support (R.bottom.val.fst_mem_support_of_mem_edges bot)
  · exact ne (R.leftEdge.symm.trans (cross.trans ((Sym2.eq_swap ..).trans R.rightEdge)))
  · exact dis (R.top.val.snd_mem_support_of_mem_edges top) R.bottom.val.start_mem_support

theorem marks : e∈R.around.edges ∧ f∈R.around.edges := by
  simp [around,Walk.edges_append,←R.leftEdge,←R.rightEdge,(Sym2.eq_swap : s(R.d,R.c)=s(R.c,R.d))]

theorem top_mem {h : Sym2 X} (he : h∈R.top.val.edges) : h∈R.around.edges := by simp [around,Walk.edges_append,he]
theorem bottom_mem {h : Sym2 X} (he : h∈R.bottom.val.edges) : h∈R.around.edges := by simp [around,Walk.edges_append,he]

end Rails

variable [Fintype X] [DecidableEq X]
theorem rails_of_connectivity (conn : VertexConnectivity G 2) (e f : G.edgeSet) :
    Nonempty (Rails G e.val f.val) := by
  let a := e.val.out.1
  let b := e.val.out.2
  let c := f.val.out.1
  let d := f.val.out.2
  have ee : s(a,b)=e.val := e.val.out_eq
  have ff : s(c,d)=f.val := f.val.out_eq
  have ab : G.Adj a b := G.mem_edgeSet.mp (ee.symm ▸ e.property)
  have cd : G.Adj c d := G.mem_edgeSet.mp (ff.symm ▸ f.property)
  obtain ⟨P,L,start,finish⟩ := menger_linkage conn ({a,b}) ({c,d}) (by simp [ab.ne]) (by simp [cd.ne])
  have eqOf {s : Fin 2→X} (inj : Function.Injective s) {p q : X} (ok : ∀ i,s i∈({p,q}:Finset X)) :
      s(s 0,s 1)=s(p,q) := by
    have ne := inj.ne (by decide : (0:Fin 2)≠1)
    have h := ok 0; have k := ok 1
    simp only [mem_insert,mem_singleton] at h k
    rcases h with h|h <;> rcases k with k|k <;> simp_all [Sym2.eq_swap]
  have l := (eqOf L.start_injective start).trans ee
  have r := (eqOf L.finish_injective finish).trans ff
  exact ⟨⟨_,_,_,_,L.path 0,L.path 1,L.disjoint (by decide),G.mem_edgeSet.mp (l.symm ▸ e.property),
    G.mem_edgeSet.mp (r.symm ▸ f.property),l,r⟩⟩

end DistinctCycleLengths.RigidApex.ThreeEdges
