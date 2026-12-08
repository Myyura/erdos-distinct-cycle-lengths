module

public import DistinctCycleLengths.V2ConnectedExtension

/-! Vertex deletion with a bound on the incident edge set. Relabel the
induced subgraph, reconnect it without new cycle lengths, and trim its
rank if necessary. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem vertex_surgery {n k b R : ℕ} {G : SimpleGraph (Fin n)}
    (_hg : G.Connected) (dg : DistinctLengths G) (rankBound : rank G ≤ R)
    (U : Finset (Fin n)) (size : U.card = k) (hk : k < n)
    (incident : (U.biUnion fun u => G.incidenceFinset u).card ≤ k+b) :
    ∃ K : SimpleGraph (Fin (n-k)), K.Connected ∧ DistinctLengths K ∧
      cycleLengths K ⊆ cycleLengths G ∧ rank G ≤ rank K+b ∧ rank K ≤ R := by
  classical
  let V : Finset (Fin n) := Uᶜ
  have hV : V.card = n-k := by simp [V,card_compl,size]
  let rel := V.equivFin.trans (finCongr hV)
  let H := G.induce (V : Set (Fin n))
  let A := H.map rel
  let iso := Iso.map rel H
  let emb : A ↪g G := (Embedding.induce (V : Set (Fin n))).comp iso.symm.toEmbedding
  have hA : DistinctLengths A := distinctLengths_pullback emb.toHom emb.injective dg
  obtain ⟨K,conn,dk,spectra,low,high⟩ := connected_trim (R := R) (by omega : 0 < n-k) A hA
  refine ⟨K,conn,dk,spectra.trans (cycleLengths_pullback emb.toHom emb.injective),?_,high⟩
  let removed := U.biUnion (fun u => G.incidenceFinset u)
  have cover : G.edgeFinset ⊆ removed ∪ (G.edgeFinset ∩ V.sym2) := by
    intro e he
    by_cases surv : e ∈ V.sym2
    · exact mem_union_right _ (mem_inter.mpr ⟨he,surv⟩)
    · rw [mem_sym2_iff] at surv
      push Not at surv
      obtain ⟨u,hu,absent⟩ := surv
      have hU : u ∈ U := by simpa [V] using absent
      exact mem_union_left _ (mem_biUnion.mpr ⟨u,hU,mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he,hu⟩⟩)
  have eH : H.edgeFinset.card = (G.edgeFinset ∩ V.sym2).card := by
    have h := congrArg Finset.card (map_edgeFinset_induce (s := (V : Set (Fin n))) (G := G))
    simpa [H,edgeFinset_card,← Nat.card_eq_fintype_card] using h
  have eA : edgeCount A = H.edgeFinset.card := by
    simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
    exact Nat.card_congr iso.symm.mapEdgeSet
  have eG : edgeCount G = G.edgeFinset.card := by
    simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card]
  have ed := (card_le_card cover).trans (card_union_le ..)
  have lost : edgeCount G ≤ edgeCount A+(k+b) := by
    rw [eG,eA,eH]
    change removed.card ≤ k+b at incident
    omega
  have rloss : rank G ≤ rank A+b := by unfold rank; omega
  omega

end
end DistinctCycleLengths.V2
