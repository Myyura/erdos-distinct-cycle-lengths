module

public import DistinctCycleLengths.Extremal
public import Mathlib.Tactic.Linarith

/-! The independent edge-deletion bound in the proof of Theorem 1.1. -/
@[expose] public section

namespace DistinctCycleLengths
open SimpleGraph Finset
noncomputable section
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))
abbrev Edge (n : ℕ) := Sym2 (Fin n)

/-- Every cycle occurs once, regardless of its basepoint or orientation. -/
def cycleSets : Finset (Finset (Edge n)) :=
  G.edgeFinset.powerset.filter (fun c =>
    ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ p.edges.toFinset = c)

theorem mem_cycleSets {c : Finset (Edge n)} : c ∈ cycleSets G ↔
    ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ p.edges.toFinset = c := by
  simp only [cycleSets, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨v,p,_,rfl⟩ e he
  exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))

theorem cycleSets_injective (hd : DistinctLengths G) :
    Set.InjOn card (↑(cycleSets G) : Set (Finset (Edge n))) := by
  intro a ha b hb eq
  obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets G).mp ha
  obtain ⟨w,q,hq,rfl⟩ := (mem_cycleSets G).mp hb
  have len : p.length = q.length := by
    simpa [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
      List.toFinset_card_of_nodup hq.isTrail.edges_nodup] using eq
  exact Finset.coe_injective (by simpa only [Walk.coe_edges_toFinset] using hd p q hp hq len)

theorem cycle_nonempty {c : Finset (Edge n)} (hc : c ∈ cycleSets G) : c.Nonempty := by
  obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets G).mp hc
  by_contra! he
  exact hp.not_nil (Walk.edgeSet_eq_empty.mp (by rw [← Walk.coe_edges_toFinset, he]; simp))

/-- For any retained edge set, the deleted edges and one representative
from each surviving cycle suffice to reach a forest. -/
theorem rank_le_deleted_add_cycles (hG : G.Connected) (K : Finset (Edge n)) (hK : K ⊆ G.edgeFinset) :
    rank G ≤ (G.edgeFinset \ K).card + ((cycleSets G).filter (· ⊆ K)).card := by
  let surv := (cycleSets G).filter (· ⊆ K)
  let pick (c : ↥surv) := (cycle_nonempty G (mem_filter.mp c.property).1).choose
  have hpick (c : ↥surv) : pick c ∈ c.val := (cycle_nonempty G (mem_filter.mp c.property).1).choose_spec
  let hits := Finset.univ.image pick
  let rem := K \ hits
  let H := fromEdgeSet (rem : Set (Edge n))
  have hrem : rem ⊆ G.edgeFinset := fun e he => hK (mem_sdiff.mp he).1
  have hsub : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    rw [edgeSet_fromEdgeSet]
    exact fun e he => mem_edgeFinset.mp (hrem he.1)
  have edges : H.edgeFinset = rem := by
    ext e
    simp only [mem_edgeFinset, H, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    exact and_iff_left_of_imp (fun h => G.not_isDiag_of_mem_edgeFinset (hrem h))
  have forest : H.IsAcyclic := by
    intro v p hp
    let c := p.edges.toFinset
    have hc : c ⊆ rem := by
      intro e he
      rw [← edges]
      exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hin : c ∈ surv := by
      apply mem_filter.mpr
      exact ⟨(mem_cycleSets G).mpr ⟨v,p.mapLe hsub,hp.mapLe hsub,by simp [c]⟩,
        fun e he => (mem_sdiff.mp (hc he)).1⟩
    let i : ↥surv := ⟨c, hin⟩
    exact (mem_sdiff.mp (hc (hpick i))).2 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨T,hHT,_,htree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hsub forest
  have hsize := Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hHT)
  rw [edges] at hsize
  have ht := htree.card_edgeFinset
  rw [Fintype.card_fin] at ht
  have hh : hits.card ≤ surv.card := by
    simpa [hits] using (card_image_le (s := (univ : Finset ↥surv)) (f := pick))
  have cover : K ⊆ rem ∪ hits := by
    intro e he
    by_cases eh : e ∈ hits <;> simp [rem, he, eh]
  have hcount := (card_le_card cover).trans (card_union_le ..)
  rw [card_sdiff_of_subset hK]
  change G.edgeFinset.card + 1 - n ≤ _
  have := card_le_card hK
  change _ ≤ _ + surv.card
  omega

end
end DistinctCycleLengths
