module
public import DistinctCycleLengths.PackedGraphs
public import DistinctCycleLengths.EvenCircuits
public import Mathlib.Data.Fintype.EquivFin

/-! Exact cycle correspondence between an edge-labelled simple graph and
mathlib walks. This lets the multigraph packing lemma accept an arbitrary
finite seed in the definition of the sharp coefficient. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Subdivision
open SimpleGraph Finset EarCount
open scoped Classical
variable {m n : ℕ} (G : Edges m n)

theorem image_cycle_walk (hl : ∀ e, (G e).1 ≠ (G e).2) (hi : Function.Injective (edgeLabel G))
    {c} (hc : c ∈ cycles G) : c.image (edgeLabel G) ∈ cycleSets (simpleModel G) := by
  let A := c.image (edgeLabel G)
  let H := SpanningTree.graphOf A
  have circ := circuit_iff.mpr ((mem_cycles_iff G c).mp hc)
  obtain ⟨e,he⟩ := circ.1
  have sub : A ⊆ (simpleModel G).edgeFinset := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    apply mem_edgeFinset.mpr
    rw [model_edgeSet G hl]
    exact ⟨i,rfl⟩
  have hEdges : H.edgeFinset = A := SpanningTree.edges_graphOf _ sub
  have adj (i) (hi : i ∈ c) : H.Adj (G i).1 (G i).2 :=
    (fromEdgeSet_adj _).mpr ⟨mem_image_of_mem _ hi,hl _⟩
  let D := H.deleteEdges {edgeLabel G e}
  let u := (G e).1
  let v := (G e).2
  have path : D.Reachable u v := by
    by_contra miss
    let col (j : Fin n) : ZMod 2 := if D.Reachable u j then 1 else 0
    have align (j : Fin m) (hj : j ∈ c) (ne : j ≠ e) :
        col (G j).1 + col (G j).2 = 0 := by
      have adjD : D.Adj (G j).1 (G j).2 :=
        (deleteEdges_adj).mpr ⟨adj j hj,fun same => ne (hi same)⟩
      have same : D.Reachable u (G j).1 ↔ D.Reachable u (G j).2 :=
        ⟨fun p => p.trans adjD.reachable,fun p => p.trans adjD.symm.reachable⟩
      by_cases h : D.Reachable u (G j).1
      · simp [col,h,same.mp h]; decide
      · have h' := not_congr same |>.mp h
        simp [col,h,h']
    have balance := circ.2.1 col
    unfold moment at balance
    rw [sum_eq_single_of_mem e he (fun j hj ne => align j hj ne)] at balance
    change col u + col v = 0 at balance
    simp [col,miss] at balance
  obtain ⟨a,p,hp,hmem⟩ := (adj_and_reachable_delete_edges_iff_exists_cycle).mp ⟨adj e he,path⟩
  have hsub : H ≤ simpleModel G := SpanningTree.graphOf_le _ sub
  let q := p.mapLe hsub
  have hq : q.IsCycle := hp.mapLe _
  have canon : q.edges.toFinset ∈ cycleSets (simpleModel G) := (mem_cycleSets _).mpr ⟨a,q,hq,rfl⟩
  let s := sourceLabels G q.edges.toFinset
  have sc : s ∈ cycles G := sourceLabels_cycle G hl hi canon
  have im := image_sourceLabels G hl (mem_powerset.mp (mem_filter.mp canon).1)
  change s.image (edgeLabel G) = _ at im
  have le : s ⊆ c := by
    intro i h
    have mem := mem_image_of_mem (edgeLabel G) h
    rw [im] at mem
    have inH : edgeLabel G i ∈ H.edgeFinset := mem_edgeFinset.mpr (p.edges_subset_edgeSet
      (List.mem_toFinset.mp (by simpa [q] using mem)))
    obtain ⟨j,hj,eq⟩ := mem_image.mp (hEdges ▸ inH)
    exact (hi eq) ▸ hj
  have scirc := circuit_iff.mpr ((mem_cycles_iff G s).mp sc)
  have eq : s = c := (circ.2.2 s le scirc.2.1).resolve_left scirc.1.ne_empty
  rwa [← eq,im]

noncomputable def edgeIndex (H : SimpleGraph (Fin n)) : Fin (edgeCount H) ≃ H.edgeSet :=
  (Fintype.equivFinOfCardEq (by simp only [edgeCount,edgeFinset_card,← Nat.card_eq_fintype_card])).symm

noncomputable def labelsOf (H : SimpleGraph (Fin n)) : Edges (edgeCount H) n :=
  fun i => ((edgeIndex H i).val).out

theorem label_eq (H : SimpleGraph (Fin n)) (i : Fin (edgeCount H)) :
    edgeLabel (labelsOf H) i = (edgeIndex H i).val := Quot.out_eq _

theorem labels_simple (H : SimpleGraph (Fin n)) :
    (∀ e, (labelsOf H e).1 ≠ (labelsOf H e).2) ∧ Function.Injective (edgeLabel (labelsOf H)) := by
  constructor
  · intro e
    have h := (edgeIndex H e).property
    rw [← label_eq] at h
    exact H.ne_of_adj h
  · intro a b h
    exact (edgeIndex H).injective (Subtype.ext (by simpa only [label_eq] using h))

theorem labels_model (H : SimpleGraph (Fin n)) : simpleModel (labelsOf H) = H := by
  apply edgeSet_injective
  rw [model_edgeSet _ (labels_simple H).1]
  ext e
  simp only [Set.mem_range,label_eq]
  exact ⟨fun ⟨i,eq⟩ => eq ▸ (edgeIndex H i).property,fun he => ⟨(edgeIndex H).symm ⟨e,he⟩,by simp⟩⟩

theorem labels_connected {H : SimpleGraph (Fin n)} (hc : H.Connected) :
    connectedOn (labelsOf H) univ univ = true := by
  apply (cut_iff_vertex _ _).mpr
  obtain ⟨v⟩ := hc.nonempty
  refine ⟨⟨v,mem_univ _⟩,?_⟩
  intro col agree a _ b _
  obtain ⟨p⟩ := hc a b
  induction p with
  | nil => rfl
  | @cons u v w uv _ ih =>
    apply Eq.trans _ (ih (mem_univ _) (mem_univ _))
    let e := (edgeIndex H).symm ⟨s(u,v),uv⟩
    have eq : edgeLabel (labelsOf H) e = s(u,v) := by simp [e,label_eq]
    have h := agree e trivial (mem_univ _) (mem_univ _)
    rcases Sym2.eq_iff.mp eq with ⟨hu,hv⟩|⟨hu,hv⟩
    · simpa only [hu,hv] using h
    · simpa only [hu,hv] using h.symm

theorem labels_distinct {H : SimpleGraph (Fin n)} (hd : DistinctLengths H) :
    Set.InjOn (fun c : Finset (Fin (edgeCount H)) => c.card) ↑(cycles (labelsOf H)) := by
  intro a ha b hb eq
  obtain ⟨hl,hi⟩ := labels_simple H
  have pa := image_cycle_walk (labelsOf H) hl hi ha
  have pb := image_cycle_walk (labelsOf H) hl hi hb
  rw [labels_model H] at pa pb
  obtain ⟨u,p,hp,epa⟩ := (mem_cycleSets _).mp pa
  obtain ⟨v,q,hq,eqb⟩ := (mem_cycleSets _).mp pb
  have plen : p.length = a.card := by
    have := congrArg card epa
    simpa only [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges,card_image_of_injective _ hi] using this
  have qlen : q.length = b.card := by
    have := congrArg card eqb
    simpa only [List.toFinset_card_of_nodup hq.isTrail.edges_nodup,Walk.length_edges,card_image_of_injective _ hi] using this
  have same := hd p q hp hq (plen.trans (eq.trans qlen.symm))
  rw [← Walk.coe_edges_toFinset,← Walk.coe_edges_toFinset,epa,eqb] at same
  exact Finset.image_injective hi (Finset.coe_injective same)

end DistinctCycleLengths.Mesh.Subdivision
