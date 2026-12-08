module
public import DistinctCycleLengths.RigidBGEars

/-! If every link is a single edge, a proper embedded skeleton can be
extended by a missing edge or by a path passing through unused vertices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

theorem ear_between_branches (a b : M.verts) (ne : a≠b)
    (w : F.graph.Walk (M.vertex (.inl a)) (M.vertex (.inl b))) (path : w.IsPath)
    (outer : ∀ z∈w.support,z∈M.drawing.old → z=M.vertex (.inl a) ∨ z=M.vertex (.inl b))
    (unused : w.length=1 → s(M.vertex (.inl a),M.vertex (.inl b))∉M.drawing.used) : Nonempty M.Ear := by
  have diff : (Sum.inl a : M.Node) ≠ .inl b := fun eq => ne (Sum.inl.inj eq)
  have ok : M.compatible (.inl a) (.inl b) := ⟨diff,by simp,by simp⟩
  obtain ⟨A⟩ := Arc.of_walk w path (M.vertex.injective.ne diff) outer M.drawing.endpoints_used unused
  exact ⟨⟨_,_,ok,A⟩⟩

theorem node_is_branch (short : ∀ i,M.inner i=0) (v : M.Node) : ∃ a : M.verts,v=.inl a := by
  rcases v with a|⟨i,j⟩
  · exact ⟨a,rfl⟩
  · exact False.elim (by have := j.isLt;have := short i;omega)

theorem ear_of_smooth (short : ∀ i,M.inner i=0) (proper : ¬Function.Surjective M.edge) :
    Nonempty M.Ear := by
  classical
  let old := M.drawing.old
  have br {x} (h : x∈old) : ∃ a : M.verts,M.vertex (.inl a)=x := by
    obtain ⟨w,rfl⟩ := h
    obtain ⟨a,rfl⟩ := M.node_is_branch short w
    exact ⟨a,rfl⟩
  by_cases full : ∀ x : Fin F.n,x∈old
  · obtain ⟨e,miss⟩ : ∃ e : F.Edge,e∉Set.range M.edge := not_forall.mp proper
    let x := e.val.out.1
    let y := e.val.out.2
    have eq : s(x,y)=e.val := e.val.out_eq
    have adj : F.graph.Adj x y := F.graph.mem_edgeSet.mp (eq.symm ▸ e.property)
    obtain ⟨a,ha⟩ := br (full x)
    obtain ⟨b,hb⟩ := br (full y)
    have ab : a≠b := fun same => adj.ne (ha.symm.trans (same ▸ hb))
    have edge : F.graph.Adj (M.vertex (.inl a)) (M.vertex (.inl b)) := by rw [ha,hb];exact adj
    apply M.ear_between_branches a b ab (.cons edge .nil) (by simp [Walk.cons_isPath_iff,edge.ne])
    · intro z hz _
      simpa using hz
    · rintro _ ⟨s,hs⟩
      apply miss;refine ⟨s,Subtype.ext ?_⟩
      rw [ha,hb,eq] at hs;exact hs
  · obtain ⟨y,hy⟩ := not_forall.mp full
    have vn : Nonempty M.verts := Fintype.card_pos_iff.mp (by have := M.rigid.1;omega)
    let a₀ := vn.some
    have cross : ∃ a : M.verts, ∃ v∉old,F.graph.Adj (M.vertex (.inl a)) v := by
      by_contra! no
      let c (z : Fin F.n) := decide (z∈old)
      have same (a b : Fin F.n) (adj : F.graph.Adj a b) (ha : a∈old) : b∈old := by
        obtain ⟨i,rfl⟩ := br ha
        by_contra fail;exact no i b fail adj
      have eq := F.rigid.2 ∅ (by simp) c (fun a _ b _ adj => decide_eq_decide.mpr
        ⟨same a b adj,same b a adj.symm⟩) (M.vertex (.inl a₀)) (by simp) y (by simp)
      simp [c,show M.vertex (.inl a₀)∈old from ⟨_,rfl⟩,hy] at eq
    obtain ⟨a,v,hv,adj⟩ := cross
    let x := M.vertex (.inl a)
    have vx : v≠x := adj.ne.symm
    obtain ⟨z,_,nz⟩ := exists_mem_notMem_of_card_lt_card (s := {a}) (t := (univ:Finset M.verts))
      (by simp only [card_singleton,card_univ];have := M.rigid.1;omega)
    have az : M.vertex (.inl z) ≠ x := fun same => nz (mem_singleton.mpr (Sum.inl.inj (M.vertex.injective same)))
    obtain ⟨t,ht,b,hb,p,path,omitX,endpoints⟩ := ear_avoiding F.graph F.rigid {x} (by simp) {v} old
      ⟨v,rfl,by simpa using vx⟩ ⟨M.vertex (.inl z),⟨_,rfl⟩,by simpa using az⟩
    change t=v at ht;subst t
    obtain ⟨k,rfl⟩ := br hb
    have xfree : x∉p.support := fun h => omitX x h (mem_singleton_self _)
    have ne : a≠k := by rintro rfl;exact xfree p.end_mem_support
    apply M.ear_between_branches a k ne (.cons adj p) (path.cons xfree)
    · intro u hu added
      rcases List.mem_cons.mp hu with eq|oldp
      · exact Or.inl eq
      · exact Or.inr ((endpoints u oldp).2 added)
    · intro one
      have zero : p.length=0 := by simpa using one
      have eq := p.getVert_zero.symm.trans (zero ▸ p.getVert_length)
      exact False.elim (hv (eq ▸ hb))

theorem has_ear (proper : ¬Function.Surjective M.edge) : Nonempty M.Ear := by
  by_cases long : ∃ i,0<M.inner i
  · obtain ⟨i,hi⟩ := long;exact M.ear_of_long i hi
  · exact M.ear_of_smooth (fun i => Nat.eq_zero_of_not_pos (fun h => long ⟨i,h⟩)) proper

end DistinctCycleLengths.RigidApex.LinkModel
