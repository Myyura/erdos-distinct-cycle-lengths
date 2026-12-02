module
public import DistinctCycleLengths.StructureTreeSeparator

/-! The Steiner tree of a station packet is the union of the unique paths
between its attachment vertices. Partitioning directions at a centroid
yields two edge-disjoint Steiner trees, including for repeated sites. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph Structure
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype V] (T : SimpleGraph V) (ht : T.IsTree)

def route (x y : V) : T.Walk x y := (ht.existsUnique_path x y).choose

omit [Fintype V] in
theorem route_spec (x y : V) : (route T ht x y).IsPath := (ht.existsUnique_path x y).choose_spec.1

variable (site : I → V)
def hull (s : Finset I) : Finset (Sym2 V) :=
  s.biUnion fun i => s.biUnion fun j => (route T ht (site i) (site j)).edges.toFinset

omit [Fintype V] in
theorem hull_mono {s t : Finset I} (sub : s⊆t) : hull T ht site s ⊆ hull T ht site t := by
  intro e he
  obtain ⟨i,hi,jMem⟩ := mem_biUnion.mp he
  obtain ⟨j,hj,edge⟩ := mem_biUnion.mp jMem
  exact mem_biUnion.mpr ⟨i,sub hi,mem_biUnion.mpr ⟨j,sub hj,edge⟩⟩

private def side (c : V) (D : V → Prop) (x : V) : Prop := x=c ∨ D (direction T ht c x)

private theorem arm (c x : V) (D : V → Prop) (ok : side T ht c D x) :
    ∃ p : T.Walk c x, ∀ y ∈ p.support, side T ht c D y := by
  classical
  by_cases eq : x=c
  · subst x
    exact ⟨.nil,fun y hy => Or.inl (by simpa using hy)⟩
  let w := direction T ht c x
  have ⟨cw,far⟩ := direction_spec T ht eq
  have d : D w := ok.resolve_left eq
  let H := T.deleteEdges {s(c,w)}
  obtain ⟨p : H.Walk w x⟩ := (mem_filter.mp far).2
  let q := p.mapLe (deleteEdges_le _)
  have qsup : q.support=p.support := by simp [q,Walk.mapLe]
  refine ⟨.cons cw q,?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact Or.inl rfl
  · have py : y∈p.support := qsup ▸ hy
    by_cases yc : y=c
    · exact Or.inl yc
    right
    have inB : y∈farBranch T c w := mem_filter.mpr ⟨mem_univ _,(p.takeUntil y py).reachable⟩
    have eq := (branch_unique T ht yc).unique (direction_spec T ht yc) ⟨cw,inB⟩
    exact eq.symm ▸ d

private theorem route_side (c x y : V) (D : V → Prop) (hx : side T ht c D x) (hy : side T ht c D y) :
    ∀ z ∈ (route T ht x y).support, side T ht c D z := by
  classical
  obtain ⟨p,hp⟩ := arm T ht c x D hx
  obtain ⟨q,hq⟩ := arm T ht c y D hy
  let a := p.reverse.append q
  have eq : a.toPath.val=route T ht x y :=
    (ht.isAcyclic.subsingleton_path x y).elim a.toPath ⟨_,route_spec T ht x y⟩ |> congrArg Subtype.val
  intro z hz
  have mem := a.support_toPath_subset_support (eq.symm ▸ hz)
  change z∈(p.reverse.append q).support at mem
  rw [Walk.support_append] at mem
  rcases List.mem_append.mp mem with l|r
  · exact hp z (by simpa using l)
  · exact hq z (List.tail_subset _ r)

theorem hull_split {s t : Finset I} (c : V) (D : V → Prop)
    (left : ∀ i∈s, site i=c ∨ D (direction T ht c (site i)))
    (right : ∀ i∈t, site i=c ∨ ¬D (direction T ht c (site i))) :
    Disjoint (hull T ht site s) (hull T ht site t) := by
  classical
  have sideOf {u : Finset I} {P : V→Prop} (good : ∀ i∈u,side T ht c P (site i)) {v w : V}
      (h : s(v,w) ∈ hull T ht site u) : T.Adj v w ∧ side T ht c P v ∧ side T ht c P w := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,hit⟩ := mem_biUnion.mp h
    let p := route T ht (site i) (site j)
    have e : s(v,w) ∈ p.edges := List.mem_toFinset.mp hit
    have col := route_side T ht c (site i) (site j) P (good i hi) (good j hj)
    exact ⟨p.adj_of_mem_edges e,col _ (p.fst_mem_support_of_mem_edges e),col _ (p.snd_mem_support_of_mem_edges e)⟩
  apply Finset.disjoint_left.mpr
  intro e a b
  induction e using Sym2.ind with
  | h v w =>
    obtain ⟨adj,va,wa⟩ := sideOf left a
    obtain ⟨_,vb,wb⟩ := sideOf (P:=fun z => ¬D z) right b
    have center (x : V) (u : side T ht c D x) (v : side T ht c (fun a => ¬D a) x) : x=c := by
      by_contra ne; exact (v.resolve_left ne) (u.resolve_left ne)
    exact adj.ne ((center v va vb).trans (center w wa wb).symm)

end
end DistinctCycleLengths.Stations
