module
public import DistinctCycleLengths.Assembly
public import DistinctCycleLengths.RankThreshold

/-! Reconnect a surviving graph without adding cycle lengths, then trim
to a requested rank by retaining a spanning tree. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open SimpleGraph Finset
open scoped Classical

theorem spectrum_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (le : G ≤ H) :
    cycleLengths G ⊆ cycleLengths H := by
  rintro _ ⟨v,p,hp,rfl⟩
  exact ⟨v,p.mapLe le,hp.mapLe _,by simp⟩

private theorem bridge_spectrum {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (apart : ¬G.Reachable u v) : cycleLengths (G ⊔ edge u v) ⊆ cycleLengths G := by
  rintro _ ⟨w,p,hp,rfl⟩
  have bridge := isBridge_sup_edge.mpr (IsBridge.of_not_reachable apart)
  have keep (e) (he : e ∈ p.edges) : e ∈ G.edgeSet := by
    have mem := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at mem
    refine mem.elim id (fun hnew => ?_)
    have eq : e = s(u,v) := (edgeSet_edge .. ▸ hnew).1
    exact (bridge.notMem_edges_of_isCycle hp (eq ▸ he)).elim
  exact ⟨w,p.transfer G keep,hp.transfer _,by simp⟩

theorem connected_cycle_extension {n : ℕ} (hn : 0 < n) (A : SimpleGraph (Fin n)) (hA : DistinctLengths A) :
    ∃ G : SimpleGraph (Fin n), A ≤ G ∧ G.Connected ∧ DistinctLengths G ∧ cycleLengths G ⊆ cycleLengths A := by
  classical
  let S := (univ : Finset (SimpleGraph (Fin n))).filter
    (fun G => A ≤ G ∧ DistinctLengths G ∧ cycleLengths G ⊆ cycleLengths A)
  obtain ⟨G,hG,best⟩ := exists_max_image S edgeCount
    (show S.Nonempty from ⟨A,mem_filter.mpr ⟨mem_univ _,le_rfl,hA,Set.Subset.rfl⟩⟩)
  obtain ⟨le,distinct,spectrum⟩ := (mem_filter.mp hG).2
  let := Fin.pos_iff_nonempty.mp hn
  refine ⟨G,le,⟨?_⟩,distinct,spectrum⟩
  intro u v
  by_contra apart
  have hi : G ⊔ edge u v ∈ S := mem_filter.mpr ⟨mem_univ _,le.trans le_sup_left,
    distinctLengths_join apart distinct,(bridge_spectrum apart).trans spectrum⟩
  have more : G < G ⊔ edge u v := by
    apply lt_of_le_of_ne le_sup_left
    intro eq
    have he : edge u v ≤ G := eq ▸ le_sup_right
    rcases (SimpleGraph.edge_le_iff (G := G)).mp he with huv|adj
    · exact apart (huv ▸ Reachable.refl _)
    · exact apart adj.reachable
  exact (edgeCount_strictMono more).not_ge (best _ hi)

private theorem trim_rank {n r : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected)
    (hr : r ≤ rank G) : ∃ H ≤ G, H.Connected ∧ rank H = r := by
  obtain ⟨T,hTG,ht⟩ := hg.exists_isTree_le
  have ht_size : T.edgeFinset.card + 1 = n := by simpa using ht.card_edgeFinset
  change r ≤ G.edgeFinset.card + 1 - n at hr
  obtain ⟨s,hsT,hsG,hc⟩ := exists_subsuperset_card_eq (edgeFinset_mono hTG)
    (show T.edgeFinset.card ≤ T.edgeFinset.card + r by omega)
    (show T.edgeFinset.card + r ≤ G.edgeFinset.card by
      have := card_le_card (edgeFinset_mono hTG); omega)
  let H := fromEdgeSet (s : Set (Sym2 (Fin n)))
  have edges : H.edgeFinset = s := by
    ext e
    simp only [mem_edgeFinset,H,edgeSet_fromEdgeSet,Set.mem_sdiff,mem_coe]
    exact and_iff_left_of_imp (fun he => G.not_isDiag_of_mem_edgeFinset (hsG he))
  have hTH : T ≤ H := edgeFinset_subset_edgeFinset.mp (by rw [edges]; exact hsT)
  have hHG : H ≤ G := edgeFinset_subset_edgeFinset.mp (by rw [edges]; exact hsG)
  refine ⟨H,hHG,ht.connected.mono hTH,?_⟩
  have hcount : edgeCount H = H.edgeFinset.card := by
    simp only [edgeCount,edgeFinset_card, ← Nat.card_eq_fintype_card]
  rw [rank,hcount,edges,hc]
  omega

theorem connected_trim {k R : ℕ} (hk : 0 < k) (A : SimpleGraph (Fin k)) (hA : DistinctLengths A) :
    ∃ K : SimpleGraph (Fin k), K.Connected ∧ DistinctLengths K ∧
      cycleLengths K ⊆ cycleLengths A ∧ min (rank A) R ≤ rank K ∧ rank K ≤ R := by
  obtain ⟨G,inc,hg,hd,hs⟩ := connected_cycle_extension hk A hA
  have ra : rank A ≤ rank G := by
    have h := edgeCount_strictMono.monotone inc
    simp only [rank]; omega
  obtain ⟨K,le,hk',eq⟩ := trim_rank hg ((min_le_left (rank A) R).trans ra)
  exact ⟨K,hk',distinctLengths_mono le hd,(spectrum_mono le).trans hs,eq.ge,eq ▸ min_le_right _ _⟩

end DistinctCycleLengths.V2
