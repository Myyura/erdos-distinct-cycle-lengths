module
public import DistinctCycleLengths.RigidPairBase

/-! The paper's pair threshold depends on the largest degree. Marks on
one link or on two incident links already attain it at every simple core. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem adjacent_or_equal_bound (rigid : VertexConnectivity G 3) (e f : G.edgeSet)
    (meet : ¬disjointEdges G e f) : (rank G - maxDegree G + 1 : ℤ) ≤ (cyclePairs (ends G) e f).card := by
  obtain ⟨v,ve,vf⟩ : ∃ v,v∈e.val ∧ v∈f.val := by simpa [disjointEdges] using meet
  obtain ⟨i,ai⟩ := realize_spoke G e ve
  obtain ⟨j,aj⟩ := realize_spoke G f vf
  have degree := le_sup (f := fun v => G.degree v) (mem_univ v)
  change G.degree v≤maxDegree G at degree
  by_cases ne : i=j
  · have cap : ({i} : Finset (G.neighborSet v)).card < (univ : Finset (G.neighborSet v)).card := by
      rw [card_singleton,card_univ,G.card_neighborSet_eq_degree]
      have h := degree_lower G rigid v;omega
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card cap
    have cnt := adjacent_actual (G := G) rigid v i k (Ne.symm (fun h => hk (mem_singleton.mpr h)))
    have sub : cyclePairs (ends G) (originalEdge G v (.inr i)) (originalEdge G v (.inr k))⊆cyclePairs (ends G) e f := by
      intro c hc;simp only [cyclePairs,mem_filter,mem_univ,true_and] at hc ⊢
      exact ⟨hc.1,ai ▸ hc.2.1,aj ▸ ne ▸ hc.2.1⟩
    have up := card_le_card sub;omega
  · have cnt := adjacent_actual (G := G) rigid v i j ne
    rw [ai,aj];omega

namespace LinkModel
variable {F : Skeleton} (M : LinkModel F)

def coreDegree := maxDegree M.normalCore.graph
def threshold : ℤ := M.excess-M.coreDegree+2

theorem rank_core (simple : M.Simple) : rank M.normalCore.graph=M.excess+1 := by
  have links := Fintype.card_congr (M.labelEquiv simple)
  have edges : Fintype.card M.links = M.normalCore.graph.edgeFinset.card :=
    links.trans (SimpleGraph.edgeFinset_card (G := M.normalCore.graph)).symm
  change (M.normalCore.graph.edgeFinset.card:ℤ) - (Fintype.card (Fin M.normalCore.n):ℤ)+1=_
  rw [←edges,Fintype.card_fin];rfl

theorem raw_meets {i j : M.links} (together : ¬M.Separate i j) : ¬disjointEdges M.normalCore.graph (M.normalTag i) (M.normalTag j) := by
  intro h;apply together;intro v hi hj
  let t := Fintype.equivFin M.verts
  apply h (t v)
  · change t v ∈ s(t (M.graph i).1,t (M.graph i).2)
    simpa [Sym2.mem_iff,t.injective.eq_iff,label] using hi
  · change t v ∈ s(t (M.graph j).1,t (M.graph j).2)
    simpa [Sym2.mem_iff,t.injective.eq_iff,label] using hj

theorem weak_meeting (simple : M.Simple) (p q : Seg M.inner) (meet : ¬M.Separate p.1 q.1) :
    M.threshold ≤ ((M.drawnPairs (M.edge p) (M.edge q)).card:ℤ) := by
  have h := adjacent_or_equal_bound M.normalCore.graph M.normalCore.rigid _ _ (M.raw_meets meet)
  have k := M.core_pair_bound simple p.1 q.1
  have l := M.draw_count p q
  rw [M.rank_core simple] at h
  dsimp only [threshold,coreDegree];omega

def WeakProperty (e f : F.Edge) := M.threshold ≤ ((M.drawnPairs e f).card:ℤ)

theorem weak_of_property (simple : M.Simple) (e f : F.Edge) (he : e∈Set.range M.edge)
    (hf : f∈Set.range M.edge) (hp : M.PairProperty e f) : M.WeakProperty e f := by
  obtain ⟨p,rfl⟩ := he;obtain ⟨q,rfl⟩ := hf
  by_cases separate : M.Separate p.1 q.1
  · have degree := (max_degree_data M.normalCore.graph M.normalCore.rigid).1
    have bound := hp p q rfl rfl separate
    change M.excess-maxDegree M.normalCore.graph+2≤_;omega
  · exact M.weak_meeting simple p q separate

end LinkModel
end DistinctCycleLengths.RigidApex
