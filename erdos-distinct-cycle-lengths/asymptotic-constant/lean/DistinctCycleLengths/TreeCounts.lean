module

public import DistinctCycleLengths.FundamentalCycles
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Counting fundamental cycles of the uniform spanning tree -/

@[expose] public section
namespace DistinctCycleLengths.SpanningTree

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n))

def completions (c : Finset (Edge n)) : ℕ := ((unicyclic G).filter (c ⊆ ·)).card
def witnessCount (c : Finset (Edge n)) (e : Edge n) : ℕ :=
  ((trees G).filter (fun T => c \ T = {e})).card
def absentCount (e : Edge n) : ℕ := ((trees G).filter (e ∉ ·)).card
def fundamentalCount (c : Finset (Edge n)) : ℕ := ((trees G).filter (fun T => (c \ T).card = 1)).card

private theorem singleton_missing {T c : Finset (Edge n)} {e : Edge n} (h : c \ T = {e}) :
    e ∈ c ∧ e ∉ T := by
  apply mem_sdiff.mp; rw [h]; exact mem_singleton_self _

theorem witnessCount_eq {c : Finset (Edge n)} (hc : c ∈ cycleSets G) (e : Edge n) :
    witnessCount G c e = if e ∈ c then completions G c else 0 := by
  by_cases he : e ∈ c
  · rw [ite_eq_left he]
    have heG : e ∈ G.edgeFinset := (mem_powerset.mp (mem_filter.mp hc).1) he
    refine card_bij' (fun T _ => insert e T) (fun U _ => U.erase e) ?_ ?_ ?_ ?_
    · intro T h
      obtain ⟨hT,hw⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨insert_missing_unicyclic G hT heG (singleton_missing hw).2, ?_⟩
      intro f hf
      by_cases hft : f ∈ T
      · exact mem_insert_of_mem hft
      · have h' : f ∈ c \ T := mem_sdiff.mpr ⟨hf,hft⟩
        rw [hw] at h'
        exact mem_insert.mpr (Or.inl (mem_singleton.mp h'))
    · intro U h
      obtain ⟨hU,hcu⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨erase_cycle_edge_tree G hU hc hcu he, ?_⟩
      ext f
      by_cases hfe : f = e
      · subst f; simp [he]
      · by_cases hfc : f ∈ c
        · simp [hfe,hfc,hcu hfc]
        · simp [hfe,hfc]
    · intro T h
      exact erase_insert (singleton_missing (mem_filter.mp h).2).2
    · intro U h
      exact insert_erase ((mem_filter.mp h).2 he)
  · rw [ite_eq_right he, witnessCount, card_eq_zero]
    apply filter_eq_empty_iff.mpr
    intro T _ h
    exact he (singleton_missing h).1

theorem absentCount_eq (e : Edge n) (he : e ∈ G.edgeFinset) :
    absentCount G e = ∑ c ∈ cycleSets G, witnessCount G c e := by
  have row (T) (hT : T ∈ trees G) :
      (if e ∉ T then 1 else 0 : ℕ) = ∑ c ∈ cycleSets G, if c \ T = {e} then 1 else 0 := by
    by_cases hn : e ∉ T
    · obtain ⟨c, ⟨hc,hw⟩, huniq⟩ := fundamental_existsUnique G hT he hn
      rw [ite_eq_left hn, sum_eq_single c]
      · simp [hw]
      · intro d hd hne
        exact ite_eq_right (fun h => hne (huniq d ⟨hd,h⟩))
      · exact fun hn => (hn hc).elim
    · rw [ite_eq_right hn]
      exact (sum_eq_zero (fun c _ => ite_eq_right (fun h => hn (singleton_missing h).2))).symm
  calc
    _ = ∑ T ∈ trees G, (if e ∉ T then 1 else 0 : ℕ) := by simp only [absentCount, sum_boole, Nat.cast_id]
    _ = ∑ T ∈ trees G, ∑ c ∈ cycleSets G, (if c \ T = {e} then 1 else 0 : ℕ) := sum_congr rfl row
    _ = _ := by rw [sum_comm]; simp [witnessCount]

theorem fundamentalCount_eq {c : Finset (Edge n)} (hc : c ∈ cycleSets G) :
    fundamentalCount G c = c.card * completions G c := by
  have row (T : Finset (Edge n)) :
      (if (c \ T).card = 1 then 1 else 0 : ℕ) = ∑ e ∈ c, if c \ T = {e} then 1 else 0 := by
    by_cases h : (c \ T).card = 1
    · obtain ⟨e,he⟩ := card_eq_one.mp h
      rw [ite_eq_left h, sum_eq_single e]
      · simp [he]
      · intro f _ hfe; exact ite_eq_right (fun hf => hfe (singleton_inj.mp (hf.symm.trans he)))
      · exact fun hn => (hn (singleton_missing he).1).elim
    · rw [ite_eq_right h]
      exact (sum_eq_zero (fun e _ => ite_eq_right (fun he => h (by rw [he,card_singleton])))).symm
  calc
    _ = ∑ T ∈ trees G, (if (c \ T).card = 1 then 1 else 0 : ℕ) := by simp [fundamentalCount]
    _ = ∑ T ∈ trees G, ∑ e ∈ c, (if c \ T = {e} then 1 else 0 : ℕ) :=
      sum_congr rfl (fun T _ => row T)
    _ = ∑ e ∈ c, witnessCount G c e := by rw [sum_comm]; simp [witnessCount]
    _ = _ := by
      simp_rw [witnessCount_eq G hc]
      simp

theorem sum_absentCount : ∑ e ∈ G.edgeFinset, absentCount G e = (trees G).card * rank G := by
  have row (T) (hT : T ∈ trees G) :
      (∑ e ∈ G.edgeFinset, if e ∉ T then 1 else 0 : ℕ) = rank G := by
    obtain ⟨hTG,ht⟩ := (tree_mem G).mp hT
    have hcard := ht.card_edgeFinset
    rw [edges_graphOf G hTG, Fintype.card_fin] at hcard
    rw [sum_boole, filter_notMem_eq_sdiff, card_sdiff_of_subset hTG]
    change G.edgeFinset.card - T.card = G.edgeFinset.card + 1 - n
    omega
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ T ∈ trees G, (if e ∉ T then 1 else 0 : ℕ) := by simp only [absentCount, sum_boole, Nat.cast_id]
    _ = ∑ T ∈ trees G, ∑ e ∈ G.edgeFinset, (if e ∉ T then 1 else 0 : ℕ) := sum_comm
    _ = _ := by rw [sum_congr rfl row]; simp

theorem sum_fundamentalCount : ∑ c ∈ cycleSets G, fundamentalCount G c = (trees G).card * rank G := by
  rw [← sum_absentCount G]
  calc
    _ = ∑ c ∈ cycleSets G, ∑ e ∈ G.edgeFinset, witnessCount G c e := by
      apply sum_congr rfl; intro c hc
      rw [fundamentalCount_eq G hc]
      simp_rw [witnessCount_eq G hc]
      have hs : c ⊆ G.edgeFinset := mem_powerset.mp (mem_filter.mp hc).1
      simp [inter_eq_right.mpr hs]
    _ = ∑ e ∈ G.edgeFinset, ∑ c ∈ cycleSets G, witnessCount G c e := sum_comm
    _ = _ := sum_congr rfl (fun e he => (absentCount_eq G e he).symm)

theorem cycle_missing_total {c : Finset (Edge n)} (hc : c ∈ cycleSets G) :
    (trees G).card ≤ ∑ e ∈ c, absentCount G e := by
  calc
    _ = ∑ _T ∈ trees G, 1 := by simp
    _ ≤ ∑ T ∈ trees G, ∑ e ∈ c, (if e ∉ T then 1 else 0 : ℕ) := by
      apply sum_le_sum; intro T hT
      obtain ⟨e,he,hn⟩ := not_subset.mp (no_tree_cycle G hT hc)
      rw [sum_boole]
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he,hn⟩⟩
    _ = _ := by rw [sum_comm]; simp only [absentCount, sum_boole, Nat.cast_id]


theorem absentCount_pos_of_cycle (hG : G.Connected) {c} (hc : c ∈ cycleSets G)
    {e} (he : e ∈ c) : 0 < absentCount G e := by
  obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets G).mp hc
  have hb : ¬G.IsBridge e := fun hb => hb.notMem_edges_of_isCycle hp (List.mem_toFinset.mp he)
  obtain ⟨T,hTD,hT⟩ := (hG.preconnected.connected_deleteEdges_of_not_isBridge hb).exists_isTree_le
  apply Finset.card_pos.mpr
  refine ⟨T.edgeFinset, mem_filter.mpr ⟨(tree_mem G).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact edgeFinset_subset_edgeFinset.mpr (hTD.trans (deleteEdges_le _))
  · simpa [graphOf] using hT
  · intro het
    have hh := edgeSet_subset_edgeSet.mpr hTD (mem_edgeFinset.mp het)
    rw [edgeSet_deleteEdges] at hh
    exact hh.2 rfl

theorem count_cycle_occupancy (c : Finset (Edge n)) :
    (∑ T ∈ trees G, (c ∩ T).card) + (∑ e ∈ c, absentCount G e) = (trees G).card * c.card := by
  have missing : (∑ e ∈ c, absentCount G e) = ∑ T ∈ trees G, (c \ T).card := by
    calc
      _ = ∑ e ∈ c, ∑ T ∈ trees G, (if e ∉ T then 1 else 0 : ℕ) := by
        simp only [absentCount, sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_comm]; simp only [sum_boole, filter_notMem_eq_sdiff, Nat.cast_id]
  rw [missing, ← sum_add_distrib]
  simp_rw [card_inter_add_card_sdiff]
  simp

theorem count_cycle_top {c : Finset (Edge n)} (hc : c ∈ cycleSets G) :
    (∑ T ∈ trees G, (c ∩ T).card.choose (c.card-1)) = fundamentalCount G c := by
  calc
    _ = ∑ T ∈ trees G, (if (c \ T).card = 1 then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro T hT
      have htotal := card_inter_add_card_sdiff c T
      obtain ⟨e,he,hn⟩ := not_subset.mp (no_tree_cycle G hT hc)
      have hpos := card_pos.mpr (show (c \ T).Nonempty from ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩)
      split_ifs with h
      · rw [show (c ∩ T).card = c.card-1 by omega, Nat.choose_self]
      · exact Nat.choose_eq_zero_of_lt (by omega)
    _ = _ := by simp [fundamentalCount]

end
end DistinctCycleLengths.SpanningTree
