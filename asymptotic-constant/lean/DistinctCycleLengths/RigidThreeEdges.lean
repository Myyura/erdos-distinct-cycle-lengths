module
public import DistinctCycleLengths.RigidThreeEdgeInitial
public import DistinctCycleLengths.RigidAdjacentTriple

/-! Lovász's three-edge theorem for finite three-connected simple
graphs. The cycle consists of original edge labels. The case of three
independent edges uses the two-rail argument of Lovász, Exercise 6.67
in *Combinatorial Problems and Exercises*. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open ThreeEdges SimpleGraph Mesh.Subdivision Finset
open scoped Classical

private theorem independent_cycle_walk {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    (conn : VertexConnectivity G 3) {a b c d x y : X}
    (ea : G.Adj a b) (fa : G.Adj c d) (ga : G.Adj x y)
    (I : Independent s(a,b) s(c,d) s(x,y)) (full : Full G s(a,b) s(c,d) s(x,y)) :
    TripleCycle G s(a,b) s(c,d) s(x,y) := by
  have right : y∈s(x,y) := Sym2.mem_mk_right ..
  have absent (t : X) (ht : t∈s(a,b)) : t≠y := fun h => I.eg _ (h ▸ ht) right
  have absent' (t : X) (ht : t∈s(c,d)) : t≠y := fun h => I.fg _ (h ▸ ht) right
  obtain ⟨R,yo⟩ := missing_vertex conn y a b c d ea fa (absent a (Sym2.mem_mk_left ..))
    (absent b (Sym2.mem_mk_right ..)) (absent' c (Sym2.mem_mk_left ..)) (absent' d (Sym2.mem_mk_right ..))
  exact solve_off_vertex R conn ga I full yo

theorem lovasz_independent_edges (F : Skeleton) (e f g : F.Edge)
    (ef : disjointEdges F.graph e f) (eg : disjointEdges F.graph e g) (fg : disjointEdges F.graph f g)
    (full : (F.graph.deleteEdges {e.val,f.val,g.val}).Connected) :
    ∃ C,Cycle (ends F.graph) C ∧ e∈C ∧ f∈C ∧ g∈C := by
  let I : Independent e.val f.val g.val := ⟨ef,eg,fg⟩
  have h : TripleCycle F.graph e.val f.val g.val := by
    let a := e.val.out
    let b := f.val.out
    let c := g.val.out
    have ea : s(a.1,a.2)=e.val := e.val.out_eq
    have fb : s(b.1,b.2)=f.val := f.val.out_eq
    have gc : s(c.1,c.2)=g.val := g.val.out_eq
    have ab : F.graph.Adj a.1 a.2 := F.graph.mem_edgeSet.mp (ea.symm ▸ e.property)
    have cd : F.graph.Adj b.1 b.2 := F.graph.mem_edgeSet.mp (fb.symm ▸ f.property)
    have xy : F.graph.Adj c.1 c.2 := F.graph.mem_edgeSet.mp (gc.symm ▸ g.property)
    have i : Independent s(a.1,a.2) s(b.1,b.2) s(c.1,c.2) := by simpa only [ea,fb,gc] using I
    have k : Full F.graph s(a.1,a.2) s(b.1,b.2) s(c.1,c.2) := by simpa only [Full,ea,fb,gc] using full
    simpa only [ea,fb,gc] using independent_cycle_walk F.rigid ab cd xy i k
  obtain ⟨v,w,hw,he,hf,hg⟩ := h
  exact ⟨walkEdges w,cycle_of_walk w hw,(mem_walkEdges ..).mpr he,(mem_walkEdges ..).mpr hf,(mem_walkEdges ..).mpr hg⟩

theorem lovasz_three_edges (F : Skeleton) (e f g : F.Edge)
    (ef : disjointEdges F.graph e f) (ge : g≠e) (gf : g≠f)
    (full : (F.graph.deleteEdges {e.val,f.val,g.val}).Connected) :
    ∃ C,Cycle (ends F.graph) C ∧ e∈C ∧ f∈C ∧ g∈C := by
  classical
  by_cases eg : disjointEdges F.graph e g
  · by_cases fg : disjointEdges F.graph f g
    · exact lovasz_independent_edges F e f g ef eg fg full
    · unfold disjointEdges at fg
      push Not at fg
      obtain ⟨u,hf,hg⟩ := fg
      obtain ⟨C,hc,lf,lg,le⟩ := adjacent_triple F f g e gf.symm u hf hg (fun he => ef u he hf)
      exact ⟨C,hc,le,lf,lg⟩
  · unfold disjointEdges at eg
    push Not at eg
    obtain ⟨u,he,hg⟩ := eg
    obtain ⟨C,hc,le,lg,lf⟩ := adjacent_triple F e g f ge.symm u he hg (ef u he)
    exact ⟨C,hc,le,lf,lg⟩

/-- Three distinct edges with no common incident vertex lie on a cycle
whenever deleting all three leaves the graph connected. -/
theorem lovasz_three_edges_general (F : Skeleton) (e f g : F.Edge) (ef : e≠f) (eg : e≠g) (fg : f≠g)
    (star : ¬∃ v,v∈e.val ∧ v∈f.val ∧ v∈g.val) (full : (F.graph.deleteEdges {e.val,f.val,g.val}).Connected) :
    ∃ C,Cycle (ends F.graph) C ∧ e∈C ∧ f∈C ∧ g∈C := by
  classical
  by_cases remote : disjointEdges F.graph e f
  · exact lovasz_three_edges F e f g remote eg.symm fg.symm full
  · unfold disjointEdges at remote
    push Not at remote
    obtain ⟨v,he,hf⟩ := remote
    exact adjacent_triple F e f g ef v he hf (fun hg => star ⟨v,he,hf,hg⟩)

end DistinctCycleLengths.RigidApex
