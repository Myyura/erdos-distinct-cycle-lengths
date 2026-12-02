module
public import DistinctCycleLengths.StationEuler
public import DistinctCycleLengths.StationClassification
public import DistinctCycleLengths.CutoffSmallRank

/-! Private station forests inside the original labelled graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount Mesh.Cutoff TwoTrees MetricTrees
open scoped Classical
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

def TreeRow.privateLabel (i : Fin r.stationCount) : Fin (r.privateEdges i) ↪ Fin m :=
  (putEdge i).trans r.edge.toEmbedding

def TreeRow.stationEdges (i : Fin r.stationCount) := univ.map (r.privateLabel i)

private theorem port_inj (i : Fin r.stationCount) :
    Function.Injective (outPort (W:=fun j => Fin (r.privateVertices j)) r.site i) := by
  rintro (b|a) (c|w) eq
  · cases b <;> cases c <;> simp_all [outPort]
  · cases b <;> contradiction
  · cases c <;> contradiction
  · simpa [outPort] using eq

section
variable {u v : ℕ} {K : Edges u v} (e : Fin u ↪ Fin m) (w : Fin v ↪ Fin n)
variable (ends : ∀ a,G (e a)=(w (K a).1,w (K a).2))

include ends in
private theorem map_forest {T : Finset (Fin u)} (free : Independent K T) : Independent G (T.map e) := by
  intro D sub even
  by_contra! nz
  obtain ⟨c,hc,take⟩ := even_contains_cycle G even nz
  have contained : c ⊆ univ.image e := (take.trans sub).trans (by rw [←map_eq_image]; exact map_subset_map.mpr (subset_univ _))
  obtain ⟨d,eq⟩ := subset_univ_image_iff.mp contained
  rw [←map_eq_image] at eq
  have localCycle := reflect_cycle K G e w ends (eq.symm ▸ (mem_cycles_iff G c).mp hc)
  have inT : d ⊆ T := map_subset_map.mp (eq.symm ▸ take.trans sub)
  exact localCycle.1.1.ne_empty (free d inT (cycle_minimal localCycle).2.1)
end

theorem TreeRow.private_forest (i : Fin r.stationCount) :
    ∃ T : Finset (Fin m), T⊆r.stationEdges i ∧ Independent G T ∧
      (r.stationEdges i \ T).card=r.stationRank i := by
  let j := Fintype.equivFin (External (Fin (r.privateVertices i)))
  let K := labelled (Equiv.refl _) j (r.station i)
  have conn : spans K univ := by
    refine ⟨⟨j (.inl false),trivial⟩,?_⟩
    intro c agree x _ y _
    obtain ⟨a,rfl⟩ := j.surjective x
    obtain ⟨b,rfl⟩ := j.surjective y
    apply (r.networkConnected i).2 (c ∘ j) _ a trivial b trivial
    exact fun e _ _ _ => agree e (mem_univ _) trivial trivial
  obtain ⟨T,hT,_⟩ := exists_tree_subset K conn
  let e := r.privateLabel i
  let w := (j.symm.toEmbedding.trans ⟨_,port_inj r i⟩).trans r.vertex.toEmbedding
  have ends (a) : G (e a) = (w (K a).1,w (K a).2) := by
    simp [e,w,K,TreeRow.privateLabel,putEdge,labelled,r.incidence,collapsed,onEnds]
  have inc : T.map e ⊆ r.stationEdges i := map_subset_map.mpr (subset_univ _)
  refine ⟨T.map e,inc,map_forest e w ends (tree_independent K hT),?_⟩
  have size := ((mem_trees K).mp hT).2
  rw [card_sdiff_of_subset inc,TreeRow.stationEdges,card_map,card_map,card_univ,Fintype.card_fin]
  simp only [External,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] at size
  unfold TreeRow.stationRank
  omega

end DistinctCycleLengths.Stations
end
