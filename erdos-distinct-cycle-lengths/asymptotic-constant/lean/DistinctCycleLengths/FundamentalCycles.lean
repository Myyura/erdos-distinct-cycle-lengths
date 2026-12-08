module

public import DistinctCycleLengths.Deletion

/-! # Fundamental cycles via unicyclic spanning subgraphs

Each unicyclic edge set is connected and has as many edges as vertices.
Deleting any edge of a cycle produces a spanning tree. This also proves
uniqueness of the cycle as a set of edges. -/

@[expose] public section

namespace DistinctCycleLengths.SpanningTree

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))
noncomputable section

abbrev graphOf (S : Finset (Edge n)) : SimpleGraph (Fin n) := fromEdgeSet (S : Set (Edge n))

theorem edges_graphOf {S : Finset (Edge n)} (hS : S ⊆ G.edgeFinset) :
    (graphOf S).edgeFinset = S := by
  ext e
  simp only [mem_edgeFinset, graphOf, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
  exact and_iff_left_of_imp (fun he => G.not_isDiag_of_mem_edgeFinset (hS he))

theorem graphOf_le {S : Finset (Edge n)} (hS : S ⊆ G.edgeFinset) : graphOf S ≤ G := by
  apply edgeFinset_subset_edgeFinset.mp
  rwa [edges_graphOf G hS]

def trees : Finset (Finset (Edge n)) :=
  G.edgeFinset.powerset.filter (fun T => (graphOf T).IsTree)

def unicyclic : Finset (Finset (Edge n)) :=
  G.edgeFinset.powerset.filter (fun U => (graphOf U).Connected ∧ U.card = n)

theorem tree_mem {T} : T ∈ trees G ↔ T ⊆ G.edgeFinset ∧ (graphOf T).IsTree := by
  simp [trees]

theorem uni_mem {U} : U ∈ unicyclic G ↔
    U ⊆ G.edgeFinset ∧ (graphOf U).Connected ∧ U.card = n := by simp [unicyclic]

theorem trees_nonempty (hG : G.Connected) : (trees G).Nonempty := by
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  refine ⟨T.edgeFinset, (tree_mem G).mpr ⟨edgeFinset_subset_edgeFinset.mpr hTG, ?_⟩⟩
  simpa [graphOf] using hT

theorem cycleSurvives {S c : Finset (Edge n)} (hS : S ⊆ G.edgeFinset) :
    c ∈ cycleSets (graphOf S) ↔ c ∈ cycleSets G ∧ c ⊆ S := by
  constructor
  · intro hc
    obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets _).mp hc
    constructor
    · exact (mem_cycleSets _).mpr ⟨v, p.mapLe (graphOf_le G hS), hp.mapLe _, by simp⟩
    · intro e he
      have hm := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [graphOf, edgeSet_fromEdgeSet] at hm
      exact hm.1
  · rintro ⟨hc,hsub⟩
    obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets _).mp hc
    have keep : ∀ e ∈ p.edges, e ∈ (graphOf S).edgeSet := by
      intro e he; apply mem_edgeFinset.mp; rw [edges_graphOf G hS]
      exact hsub (List.mem_toFinset.mpr he)
    exact (mem_cycleSets _).mpr ⟨v, p.transfer _ keep, hp.transfer _, by simp⟩

theorem no_tree_cycle {T c} (hT : T ∈ trees G) (hc : c ∈ cycleSets G) : ¬ c ⊆ T := by
  intro hin
  obtain ⟨v,p,hp,_⟩ := (mem_cycleSets _).mp
    ((cycleSurvives G ((tree_mem G).mp hT).1).mpr ⟨hc,hin⟩)
  exact ((tree_mem G).mp hT).2.isAcyclic p hp

private theorem erase_graph {U : Finset (Edge n)} (e : Edge n) :
    graphOf (U.erase e) = (graphOf U).deleteEdges {e} := by
  apply edgeSet_injective
  ext f
  simp [graphOf, edgeSet_fromEdgeSet, and_assoc, and_comm]

theorem erase_cycle_edge_tree {U c : Finset (Edge n)} (hU : U ∈ unicyclic G)
    (hc : c ∈ cycleSets G) (hsub : c ⊆ U) {e : Edge n} (he : e ∈ c) :
    U.erase e ∈ trees G := by
  obtain ⟨hUG,hconn,hcard⟩ := (uni_mem G).mp hU
  have heU := hsub he
  have hcU := (cycleSurvives G hUG).mpr ⟨hc,hsub⟩
  obtain ⟨v,p,hp,pc⟩ := (mem_cycleSets _).mp hcU
  have hb : ¬(graphOf U).IsBridge e := by
    intro hb
    apply hb.notMem_edges_of_isCycle hp
    apply List.mem_toFinset.mp
    rwa [pc]
  have hEG := (erase_subset e U).trans hUG
  apply (tree_mem G).mpr
  refine ⟨hEG, isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩⟩
  · rw [erase_graph]
    exact hconn.preconnected.connected_deleteEdges_of_not_isBridge hb
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, edges_graphOf G hEG,
      card_erase_of_mem heU, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hp := card_pos.mpr (show U.Nonempty from ⟨e,heU⟩)
    omega

theorem unicyclic_exists_cycle {U} (hU : U ∈ unicyclic G) :
    ∃ c ∈ cycleSets G, c ⊆ U := by
  obtain ⟨hUG,hconn,hcard⟩ := (uni_mem G).mp hU
  have hcy : ¬ (graphOf U).IsAcyclic := by
    intro hh
    have htree : (graphOf U).IsTree := ⟨hconn,hh⟩
    have hsize := htree.card_edgeFinset
    rw [edges_graphOf G hUG, hcard, Fintype.card_fin] at hsize
    omega
  unfold SimpleGraph.IsAcyclic at hcy
  push Not at hcy
  obtain ⟨v,p,hp⟩ := hcy
  exact ⟨p.edges.toFinset, (cycleSurvives G hUG).mp
    ((mem_cycleSets _).mpr ⟨v,p,hp,rfl⟩)⟩

theorem unicyclic_cycle_unique {U c d} (hU : U ∈ unicyclic G)
    (hc : c ∈ cycleSets G) (hcu : c ⊆ U) (hd : d ∈ cycleSets G) (hdu : d ⊆ U) : c = d := by
  have sub {C D} (hC : C ∈ cycleSets G) (hCU : C ⊆ U)
      (hD : D ∈ cycleSets G) (hDU : D ⊆ U) : C ⊆ D := by
    intro e he
    by_contra hn
    apply no_tree_cycle G (erase_cycle_edge_tree G hU hC hCU he) hD
    exact fun f hf => mem_erase.mpr ⟨fun h => hn (h ▸ hf), hDU hf⟩
  exact Subset.antisymm (sub hc hcu hd hdu) (sub hd hdu hc hcu)

theorem insert_missing_unicyclic {T : Finset (Edge n)} (hT : T ∈ trees G)
    {e : Edge n} (he : e ∈ G.edgeFinset) (hn : e ∉ T) : insert e T ∈ unicyclic G := by
  obtain ⟨hTG,htree⟩ := (tree_mem G).mp hT
  have hcard := htree.card_edgeFinset
  rw [edges_graphOf G hTG, Fintype.card_fin] at hcard
  apply (uni_mem G).mpr
  exact ⟨insert_subset he hTG,
    htree.connected.mono (fromEdgeSet_mono (Finset.coe_subset.mpr (subset_insert e T))), (card_insert_of_notMem hn).trans hcard⟩

/-- Exactly one simple cycle uses a given absent edge and otherwise only tree edges. -/
theorem fundamental_existsUnique {T : Finset (Edge n)} (hT : T ∈ trees G)
    {e : Edge n} (he : e ∈ G.edgeFinset) (hn : e ∉ T) :
    ∃! c, c ∈ cycleSets G ∧ c \ T = {e} := by
  let U := insert e T
  have hU : U ∈ unicyclic G := insert_missing_unicyclic G hT he hn
  obtain ⟨c,hc,hcu⟩ := unicyclic_exists_cycle G hU
  have hec : e ∈ c := by
    by_contra h
    apply no_tree_cycle G hT hc
    intro f hf
    exact (mem_insert.mp (hcu hf)).resolve_left (fun hfe => h (hfe ▸ hf))
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · ext f
    constructor
    · intro hf
      exact mem_singleton.mpr ((mem_insert.mp (hcu (mem_sdiff.mp hf).1)).resolve_right (mem_sdiff.mp hf).2)
    · intro hf
      rcases mem_singleton.mp hf with rfl
      exact mem_sdiff.mpr ⟨hec,hn⟩
  · rintro d ⟨hd,hed⟩
    apply unicyclic_cycle_unique G hU hd _ hc hcu
    intro f hf
    by_cases hft : f ∈ T
    · exact mem_insert_of_mem hft
    · have h' : f ∈ d \ T := mem_sdiff.mpr ⟨hf,hft⟩
      rw [hed] at h'
      exact mem_insert.mpr (Or.inl (mem_singleton.mp h'))

end
end DistinctCycleLengths.SpanningTree
