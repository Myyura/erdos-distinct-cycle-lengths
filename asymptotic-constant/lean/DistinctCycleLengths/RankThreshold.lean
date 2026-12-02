module
public import DistinctCycleLengths.Limit
public import DistinctCycleLengths.Padding

/-! Rank and order in Section 6. The threshold equivalence is proved on
every rank for which an admissible graph exists. -/
@[expose] public section
namespace DistinctCycleLengths
open SimpleGraph Finset
open scoped Classical

/-- Every rank up to that of a given connected admissible graph occurs at
the same order, by keeping a spanning tree and the right number of chords. -/
theorem realize_smaller_rank {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hg : G.Connected) (hd : DistinctLengths G) (hr : r ≤ rank G) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ DistinctLengths H ∧ rank H = r := by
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
  refine ⟨H,ht.connected.mono hTH,distinctLengths_mono hHG hd,?_⟩
  have hcount : edgeCount H = H.edgeFinset.card := by
    simp only [edgeCount,edgeFinset_card, ← Nat.card_eq_fintype_card]
  rw [rank,hcount,edges,hc]
  omega

def realizableOrders (r : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin n), G.Connected ∧ DistinctLengths G ∧ rank G = r}

noncomputable def leastOrder (r : ℕ) := sInf (realizableOrders r)

noncomputable def maxRank (n : ℕ) := extremalEdges n + 1 - n

theorem realizable_iff_le_maxRank {n r : ℕ} (hn : 0 < n) :
    n ∈ realizableOrders r ↔ r ≤ maxRank n := by
  constructor
  · rintro ⟨G,_,hd,rfl⟩
    have := edgeCount_le_extremalEdges hd
    unfold rank maxRank
    omega
  · intro hr
    let := Fin.pos_iff_nonempty.mp hn
    obtain ⟨G,hd,he⟩ := extremal_attained n
    exact realize_smaller_rank (extremal_connected hd he) hd (by simpa [rank,he,maxRank] using hr)

theorem rank_threshold {r n : ℕ} (hr : (realizableOrders r).Nonempty) (hn : 0 < n) :
    r ≤ maxRank n ↔ leastOrder r ≤ n := by
  refine ⟨fun h => Nat.sInf_le ((realizable_iff_le_maxRank hn).mpr h), ?_⟩
  intro h
  have attained : leastOrder r ∈ realizableOrders r := Nat.sInf_mem hr
  obtain ⟨G,hg,_⟩ := attained
  obtain ⟨v⟩ := hg.nonempty
  have hmin : 0 < leastOrder r := Fin.pos_iff_nonempty.mpr ⟨v⟩
  have hp := pad_surplus hmin h
  have ha := (realizable_iff_le_maxRank hmin).mp (Nat.sInf_mem hr)
  unfold maxRank at *
  omega

/-- Minimum edge count at an attainable rank, expressed without natural
subtraction at the rank-zero boundary. -/
noncomputable def minimumEdges (r : ℕ) := sInf
  {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ DistinctLengths G ∧ rank G = r ∧ edgeCount G = m}

theorem minimumEdges_add_one {r : ℕ} (hr : (realizableOrders r).Nonempty) :
    minimumEdges r + 1 = leastOrder r + r := by
  have ho : leastOrder r ∈ realizableOrders r := Nat.sInf_mem hr
  obtain ⟨G,hg,hd,rg⟩ := ho
  have hsize {n : ℕ} (H : SimpleGraph (Fin n)) (hc : H.Connected) (he : rank H = r) :
      edgeCount H + 1 = n + r := by
    have h := rank_eq_of_connected hc
    rw [he] at h
    exact_mod_cast (show (edgeCount H : ℝ) + 1 = (n : ℝ) + r by linarith)
  let costs := {m : ℕ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.Connected ∧ DistinctLengths H ∧ rank H = r ∧ edgeCount H = m}
  have mem : edgeCount G ∈ costs := ⟨_,G,hg,hd,rg,rfl⟩
  have hle : minimumEdges r ≤ edgeCount G := Nat.sInf_le mem
  have ha : minimumEdges r ∈ costs := Nat.sInf_mem ⟨_, mem⟩
  obtain ⟨n,H,hc,hD,hR,hM⟩ := ha
  have lo : leastOrder r ≤ n := Nat.sInf_le (show n ∈ realizableOrders r from ⟨H,hc,hD,hR⟩)
  have := hsize H hc hR
  have := hsize G hg rg
  omega

end DistinctCycleLengths
