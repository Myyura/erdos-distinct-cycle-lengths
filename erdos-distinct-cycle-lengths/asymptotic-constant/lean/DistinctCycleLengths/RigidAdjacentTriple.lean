module
public import DistinctCycleLengths.RigidWalkCircuit

/-! For two edges incident with the same vertex, delete that vertex and
join the surviving neighbors by a simple path through the third edge. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Mesh.Subdivision
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}

theorem adjacent_triple_walk (rigid : VertexConnectivity G 3) (e f g : G.edgeSet)
    (ef : e≠f) (u : X) (he : u∈e.val) (hf : u∈f.val) (hg : u∉g.val) :
    ∃ p : G.Walk u u,p.IsCycle ∧ e.val∈p.edges ∧ f.val∈p.edges ∧ g.val∈p.edges := by
  let a := Sym2.Mem.other he
  let b := Sym2.Mem.other hf
  have qa : s(u,a)=e.val := Sym2.other_spec he
  have qb : s(u,b)=f.val := Sym2.other_spec hf
  have ua : G.Adj u a := G.mem_edgeSet.mp (qa.symm ▸ e.property)
  have ub : G.Adj u b := G.mem_edgeSet.mp (qb.symm ▸ f.property)
  have ab : a≠b := fun eq => ef (Subtype.ext (qa.symm.trans ((congrArg (Sym2.mk u) eq).trans qb)))
  let x := g.val.out.1
  let y := g.val.out.2
  have qg : s(x,y)=g.val := g.val.out_eq
  have xy : G.Adj x y := G.mem_edgeSet.mp (qg.symm ▸ g.property)
  let a' : Off u := ⟨a,ua.ne.symm⟩
  let b' : Off u := ⟨b,ub.ne.symm⟩
  let x' : Off u := ⟨x,fun eq => hg (eq ▸ qg ▸ Sym2.mem_mk_left ..)⟩
  let y' : Off u := ⟨y,fun eq => hg (eq ▸ qg ▸ Sym2.mem_mk_right ..)⟩
  obtain ⟨p,path,on⟩ := path_through_edge (vertexConnectivity_delete G rigid u)
    (show a'≠b' from fun eq => ab (congrArg Subtype.val eq)) (show (G.induce (Off u)).Adj x' y' from xy)
  let incl := SimpleGraph.Embedding.induce (G := G) (Off u)
  let w : G.Walk a b := p.map incl.toHom
  have free : u∉w.support := by
    change u∉(p.map incl.toHom).support
    rw [Walk.support_map]
    rintro h;obtain ⟨v,_,eq⟩ := List.mem_map.mp h;exact v.property eq
  have keep : g.val∈w.edges := by
    change g.val∈(p.map incl.toHom).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨s(x',y'),on,qg⟩
  let q := w.concat ub.symm
  let c := Walk.cons ua q
  have pq : q.IsPath := (w.isPath_concat _).mpr ⟨path.map incl.injective,free⟩
  have miss : s(u,a)∉q.edges := by
    rw [show q.edges=w.edges ++ [s(b,u)] by rw [Walk.edges_concat,List.concat_eq_append],List.mem_append]
    rintro (h|h)
    · exact free (w.fst_mem_support_of_mem_edges h)
    · have eq : s(u,a)=s(b,u) := List.mem_singleton.mp h
      exact ef (Subtype.ext (qa.symm.trans (eq.trans ((Sym2.eq_swap ..).trans qb))))
  have cyc : c.IsCycle := (q.cons_isCycle_iff ua).mpr ⟨pq,miss⟩
  refine ⟨c,cyc,?_,?_,?_⟩
  · exact qa ▸ List.mem_cons_self
  · rw [show c.edges=s(u,a)::q.edges from rfl]
    apply List.mem_cons_of_mem
    rw [show q.edges=w.edges ++ [s(b,u)] by rw [Walk.edges_concat,List.concat_eq_append]]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr (qb.symm.trans (Sym2.eq_swap ..))))
  · rw [show c.edges=s(u,a)::q.edges from rfl]
    apply List.mem_cons_of_mem
    rw [show q.edges=w.edges ++ [s(b,u)] by rw [Walk.edges_concat,List.concat_eq_append]]
    exact List.mem_append.mpr (Or.inl keep)

theorem adjacent_triple (F : Skeleton) (e f g : F.Edge)
    (ef : e≠f) (u : Fin F.n) (he : u∈e.val) (hf : u∈f.val) (hg : u∉g.val) :
    ∃ C,Cycle (ends F.graph) C ∧ e∈C ∧ f∈C ∧ g∈C := by
  obtain ⟨p,cyc,a,b,d⟩ := adjacent_triple_walk F.rigid e f g ef u he hf hg
  exact ⟨walkEdges p,cycle_of_walk p cyc,(mem_walkEdges ..).mpr a,(mem_walkEdges ..).mpr b,(mem_walkEdges ..).mpr d⟩

end DistinctCycleLengths.RigidApex
