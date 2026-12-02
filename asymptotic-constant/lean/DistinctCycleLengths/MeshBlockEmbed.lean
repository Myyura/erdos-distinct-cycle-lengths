module

public import DistinctCycleLengths.MeshBlockSplit
public import DistinctCycleLengths.MeshSubdivisionRows

/-! Embedding a labelled block leaf in the parent graph preserves cycle
edge sets, including their cardinalities. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.BlockSplit
open Finset Subdivision
open scoped Classical
noncomputable section

theorem cycle_of_embedding {E E' V V' : Type*} [DecidableEq V] [DecidableEq V']
    (G : E → V × V) (H : E' → V' × V') (e : E ↪ E') (v : V ↪ V')
    (onEnds : ∀ i, H (e i) = (v (G i).1,v (G i).2)) {s : Finset E}
    (hs : Cycle G s) : Cycle H (s.map e) := by
  refine ⟨⟨hs.1.1.map,?_⟩,?_⟩
  · intro c align x hx y hy
    obtain ⟨x,hxs,rfl⟩ := mem_map.mp hx
    obtain ⟨y,hys,rfl⟩ := mem_map.mp hy
    simpa only [onEnds,Function.comp_apply] using hs.1.2 (c ∘ v) (fun i hi => by
      simpa [Function.comp_def,onEnds] using align (e i) (mem_map_of_mem e hi)) x hxs y hys
  · intro w
    by_cases hit : ∃ z, v z = w
    · obtain ⟨z,rfl⟩ := hit
      simpa [degree,onEnds] using hs.2 z
    · push Not at hit
      left; simp [degree,onEnds,hit]

variable {m n : ℕ} (G : Edges m n) {A : Finset (Fin m)} {U : Finset (Fin n)}
def restricted (inside : Inside G A U) (i : ↥A) : ↥U × ↥U :=
  (⟨(G i.val).1,(inside i i.property).1⟩,⟨(G i.val).2,(inside i i.property).2⟩)

def encoded (inside : Inside G A U) : Edges A.card U.card :=
  labelled A.equivFin U.equivFin (restricted G inside)

def edgeEmbedding (A : Finset (Fin m)) : Fin A.card ↪ Fin m :=
  A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))

theorem encoded_cycle (inside : Inside G A U) {s : Finset (Fin A.card)}
    (hs : s ∈ cycles (encoded G inside)) : s.map (edgeEmbedding A) ∈ cycles G := by
  apply (mem_cycles_iff ..).mpr
  apply cycle_of_embedding (encoded G inside) G (edgeEmbedding A)
    (U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U)))
  · intro i; simp [encoded,labelled,edgeEmbedding,restricted]
  · exact (mem_cycles_iff ..).mp hs

private theorem restrict_conn (inside : Inside G A U) (W : Finset (Fin n)) (sub : W ⊆ U)
    (hc : connectedOn G A W = true) :
    VertexConnected (restricted G inside) (fun w => w.val ∈ W) (fun _ => True) := by
  rw [connectedOn,decide_eq_true_eq] at hc
  obtain ⟨⟨v,hv⟩,cuts⟩ := hc
  refine ⟨⟨⟨v,sub hv⟩,hv⟩,?_⟩
  intro c align a ha b hb
  by_contra ne
  let T := U.attach.filter (fun x => c x = c a)
  let C := T.map (Function.Embedding.subtype (· ∈ U))
  have mem (x : ↥U) : x.val ∈ C ↔ c x = c a := by
    simp [C,T]
  have left : (W ∩ C).Nonempty := ⟨a,mem_inter.mpr ⟨ha,(mem a).mpr rfl⟩⟩
  have right : (W \ C).Nonempty := ⟨b,mem_sdiff.mpr ⟨hb,fun h => ne ((mem b).mp h).symm⟩⟩
  obtain ⟨e,he,h₁,h₂,cross⟩ := cuts C left right
  let i : ↥A := ⟨e,he⟩
  let x := (restricted G inside i).1
  let y := (restricted G inside i).2
  have ca := align i trivial h₁ h₂
  change c x = c y at ca
  change x.val ∈ C ↔ y.val ∉ C at cross
  rw [mem x,mem y,ca] at cross
  tauto

theorem encoded_block (inside : Inside G A U) (raw : RawBlock G A U) :
    isCyclicBlock (encoded G inside) = true := by
  simp only [isCyclicBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases raw with small|⟨nl,h⟩
  · exact Or.inl small
  right
  refine ⟨fun i eq => ?_,?_⟩
  · let e := A.equivFin.symm i
    exact nl e e.property (congrArg Subtype.val (U.equivFin.injective eq))
  rcases h with h|⟨big,full,deletions⟩
  · exact Or.inl h
  right
  refine ⟨⟨big,?_⟩,?_⟩
  · apply (cut_relabel A.equivFin U.equivFin _ _).mpr
    simpa using restrict_conn G inside U Subset.rfl full
  · intro w
    apply (cut_relabel A.equivFin U.equivFin _ _).mpr
    let z := U.equivFin.symm w
    have eq (v : ↥U) : U.equivFin v ≠ w ↔ v.val ≠ z.val := by
      apply not_congr
      exact ⟨fun h => congrArg Subtype.val (U.equivFin.eq_symm_apply.mpr h),
        fun h => U.equivFin.eq_symm_apply.mp (Subtype.ext h)⟩
    simpa [eq] using restrict_conn G inside (U.erase z.val) (erase_subset ..) (deletions z z.property)

end
end DistinctCycleLengths.Mesh.BlockSplit
