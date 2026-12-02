module
public import DistinctCycleLengths.StationPackets
public import DistinctCycleLengths.StationEuler
public import DistinctCycleLengths.MeshBlockEmbed

/-! The edges of a packet's tree hull connect all its marked sites and
all endpoints that the packet retains. This includes a packet entirely
attached at a single vertex. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph Mesh Mesh.Subdivision Mesh.BlockSplit MetricTrees
open scoped Classical
noncomputable section
variable {V I : Type*} (T : SimpleGraph V) (tree : T.IsTree) (site : I→V)

def hullVertices (s : Finset I) : Finset V :=
  s.biUnion fun i => s.biUnion fun j => (route T tree (site i) (site j)).support.toFinset

theorem site_mem_hull {s : Finset I} {i : I} (hi : i∈s) : site i ∈ hullVertices T tree site s :=
  mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr (Walk.start_mem_support _)⟩⟩

theorem hull_ends {s : Finset I} {x y : V} (e : s(x,y) ∈ hull T tree site s) :
    T.Adj x y ∧ x ∈ hullVertices T tree site s ∧ y ∈ hullVertices T tree site s := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp e
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
  let p := route T tree (site i) (site j)
  have inP : s(x,y)∈p.edges := List.mem_toFinset.mp h
  have node (z) (hz : z∈p.support) : z∈hullVertices T tree site s :=
    mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,List.mem_toFinset.mpr hz⟩⟩
  exact ⟨p.adj_of_mem_edges inP,node _ (p.fst_mem_support_of_mem_edges inP),node _ (p.snd_mem_support_of_mem_edges inP)⟩

private theorem aligned_walk {x y : V} (p : T.Walk x y) (c : V→Bool)
    (agree : ∀ u v,s(u,v)∈p.edges → c u=c v) : ∀ z∈p.support,c z=c x := by
  induction p with
  | @nil x => intro z hz; exact congrArg c (by simpa using hz : z=x)
  | @cons x y v xy p ih =>
    have first := agree x y (by simp)
    have later := ih (fun u v h => agree u v (List.mem_cons_of_mem _ h))
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rfl
    · exact (later z hz).trans first.symm

theorem hull_connected (s : Finset I) (nonempty : s.Nonempty) (c : V→Bool)
    (agree : ∀ u v,s(u,v)∈hull T tree site s → c u=c v) :
    ∀ u ∈ hullVertices T tree site s, ∀ v ∈ hullVertices T tree site s, c u=c v := by
  obtain ⟨a,ha⟩ := nonempty
  have run {i j} (hi : i∈s) (hj : j∈s) := aligned_walk T (route T tree (site i) (site j)) c
    (fun u v h => agree u v (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,List.mem_toFinset.mpr h⟩⟩))
  have col {z} (hz : z∈hullVertices T tree site s) : c z=c (site a) := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hz
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    exact (run hi hj _ (List.mem_toFinset.mp h)).trans (run ha hi _ (Walk.end_mem_support _))
  exact fun _ h _ h' => (col h).trans (col h').symm

variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

def TreeRow.keptTree (s : Finset (Fin r.stationCount)) : Finset (Fin r.treeEdges) :=
  univ.filter (fun e => edgeLabel r.tree e ∈ hull r.simpleTree r.isTree r.site s)
def TreeRow.keptVertices (s : Finset (Fin r.stationCount)) :=
  hullVertices r.simpleTree r.isTree r.site s

theorem TreeRow.hull_inside (s : Finset (Fin r.stationCount)) :
    Inside r.tree (r.keptTree s) (r.keptVertices s) :=
  fun _ he => (hull_ends r.simpleTree r.isTree r.site (mem_filter.mp he).2).2

theorem TreeRow.hull_size (s : Finset (Fin r.stationCount)) (ne : s.Nonempty) :
    (r.keptVertices s).card ≤ (r.keptTree s).card+1 := by
  let A := r.keptTree s
  let U := r.keptVertices s
  have inside := r.hull_inside s
  let H := encoded r.tree inside
  have span : spans H univ := by
    obtain ⟨i,hi⟩ := ne
    have us : r.site i ∈ U := site_mem_hull _ _ _ hi
    refine ⟨⟨U.equivFin ⟨_,us⟩,trivial⟩,?_⟩
    intro col mono a _ b _
    let c (v : Fin r.treeVertices) := if h : v∈U then col (U.equivFin ⟨v,h⟩) else false
    have same (x y) (e : s(x,y)∈hull r.simpleTree r.isTree r.site s) : c x=c y := by
      have adj := (hull_ends r.simpleTree r.isTree r.site e).1
      have orig := skeleton_edges_subset r.tree univ (mem_edgeFinset.mpr (show s(x,y) ∈ (skeleton r.tree univ).edgeSet from adj))
      obtain ⟨f,_,pair⟩ := mem_image.mp orig
      have inc : f∈A := mem_filter.mpr ⟨mem_univ _,pair ▸ e⟩
      have h := mono (A.equivFin ⟨f,inc⟩) (mem_univ _) trivial trivial
      change col (H (A.equivFin ⟨f,inc⟩)).1=col (H (A.equivFin ⟨f,inc⟩)).2 at h
      have agree : c (r.tree f).1=c (r.tree f).2 := by
        simpa [H,A,U,encoded,labelled,restricted,c,(inside f inc).1,(inside f inc).2] using h
      rcases Sym2.eq_iff.mp pair with ⟨aa,bb⟩|⟨aa,bb⟩
      · simpa [← aa,← bb] using agree
      · simpa [← aa,← bb] using agree.symm
    have all := hull_connected r.simpleTree r.isTree r.site s ⟨i,hi⟩ c same
    have h := all _ (U.equivFin.symm a).property _ (U.equivFin.symm b).property
    simpa [c,(U.equivFin.symm a).property,(U.equivFin.symm b).property] using h
  simpa using spans_size H span

end
end DistinctCycleLengths.Stations
