module

public import DistinctCycleLengths.CutoffResources
public import DistinctCycleLengths.MeshZeroForest

/-! An active block at K ≥ 2 has rank at least three. This uses a genuine
spanning tree and identifies every ambient cycle supported on the block
with the corresponding cycle in its own vertex and edge labels. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset EarCount MetricTrees Subdivision BlockSplit
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n)

theorem reflect_cycle {E E' V V' : Type*} [DecidableEq V] [DecidableEq V']
    (g : E → V × V) (h : E' → V' × V') (e : E ↪ E') (v : V ↪ V')
    (ends : ∀ i, h (e i) = (v (g i).1,v (g i).2)) {s : Finset E} (cs : Cycle h (s.map e)) :
    Cycle g s := by
  refine ⟨⟨(map_nonempty.mp cs.1.1),?_⟩,?_⟩
  · intro col agree i hi j hj
    let ext := Function.extend v col (fun _ => false)
    have same (a) : ext (v a) = col a := v.injective.extend_apply _ _ _
    have mono (b) (hb : b ∈ s.map e) : ext (h b).1 = ext (h b).2 := by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
      simpa only [ends,same] using agree a ha
    have eq := cs.1.2 ext mono (e i) (mem_map_of_mem e hi) (e j) (mem_map_of_mem e hj)
    simpa only [ends,same] using eq
  · intro a
    simpa [degree,ends] using cs.2 (v a)

theorem piece_cycle_count (p : Piece G) :
    (pieceCycles G p).card = (cycles (encoded G p.property.2.1)).card := by
  let A := p.val.1
  let U := p.val.2
  let H := encoded G p.property.2.1
  let e := edgeEmbedding A
  let v := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have ends (i) : G (e i) = (v (H i).1,v (H i).2) := by simp [H,encoded,labelled,e,v,A,U,edgeEmbedding,restricted]
  have eq : (cycles H).image (Finset.map e) = pieceCycles G p := by
    apply Subset.antisymm
    · intro C hc
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
      refine mem_filter.mpr ⟨encoded_cycle G p.property.2.1 hs,?_⟩
      intro a ha; obtain ⟨b,_,rfl⟩ := mem_map.mp ha
      exact (A.equivFin.symm b).property
    · intro C hc
      obtain ⟨orig,inc⟩ := mem_filter.mp hc
      have pre : C ⊆ univ.image e := by
        intro a ha
        let b : A := ⟨a,inc ha⟩
        exact mem_image.mpr ⟨A.equivFin b,mem_univ _,by simp [e,edgeEmbedding,b]⟩
      obtain ⟨s,hs⟩ := subset_univ_image_iff.mp pre
      rw [← map_eq_image] at hs
      refine mem_image.mpr ⟨s,(mem_cycles_iff H s).mpr (reflect_cycle H G e v ends ?_),hs⟩
      rw [hs]; exact (mem_cycles_iff G C).mp orig
  rw [← eq,card_image_of_injective _ (map_injective e)]

theorem cycle_upper (conn : spans G univ) : (cycles G).card ≤ 2^(m+1-n) := by
  obtain ⟨T,hT,_⟩ := exists_tree_subset G conn
  let f (s : Finset (Fin m)) := s \ T
  have ev (s) (hs : s ∈ cycles G) : EvenEdges G s := (cycle_minimal ((mem_cycles_iff G s).mp hs)).2.1
  have inj : Set.InjOn f (cycles G) := fun _ hs _ ht => equal_outside_forest (tree_independent G hT) (ev _ hs) (ev _ ht)
  have inc : (cycles G).image f ⊆ (univ \ T).powerset := by
    intro s hs
    obtain ⟨C,_,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (fun e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩)
  have h := card_le_card inc
  have size := ((mem_trees G).mp hT).2
  rw [card_image_of_injOn inj,card_powerset,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
  rwa [show m+1-n = m-T.card by omega]

theorem active_rank_three (p : Piece G) (k : ℕ) (hk : 2 ≤ k) (act : k^2 < (pieceCycles G p).card) :
    3 ≤ pieceRank G p := by
  let H := encoded G p.property.2.1
  have hc : spans H univ := by
    simpa [spans,H] using block_connected (encoded_block G p.property.2.1 p.property.2.2)
  have ct := cycle_upper H hc
  rw [piece_cycle_count] at act
  by_contra! small
  have ub : 2^(pieceRank G p) ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
  change (cycles H).card ≤ 2^(pieceRank G p) at ct
  change k^2 < (cycles H).card at act
  nlinarith

end
end DistinctCycleLengths.Mesh.Cutoff
