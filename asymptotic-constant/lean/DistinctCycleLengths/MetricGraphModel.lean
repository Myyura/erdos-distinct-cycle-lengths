module

public import DistinctCycleLengths.MeshSubdivisionBlock
public import DistinctCycleLengths.Deletion

/-! Relating edge labels on a simple subdivision to unoriented walks. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Subdivision
open SimpleGraph Finset
open scoped Classical

variable {E V : Type*}

def edgeLabel (G : E → V × V) (e : E) : Sym2 V := s((G e).1, (G e).2)

def simpleModel (G : E → V × V) := SimpleGraph.fromEdgeSet (Set.range (edgeLabel G))

theorem model_edgeSet (G : E → V × V) (hl : ∀ e, (G e).1 ≠ (G e).2) :
    (simpleModel G).edgeSet = Set.range (edgeLabel G) := by
  rw [simpleModel,edgeSet_fromEdgeSet]
  ext z
  refine ⟨fun h => h.1,fun hz => ⟨hz,?_⟩⟩
  obtain ⟨e,rfl⟩ := hz
  exact fun hh => hl e (Sym2.mk_isDiag_iff.mp hh)

theorem model_connected (G : E → V × V)
    (hc : VertexConnected G (fun _ => True) (fun _ => True)) : (simpleModel G).Connected := by
  obtain ⟨⟨v,-⟩,conn⟩ := hc
  let : Nonempty V := ⟨v⟩
  constructor
  intro a b
  let col (v : V) := decide ((simpleModel G).Reachable a v)
  have align (e : E) : col (G e).1 = col (G e).2 := by
    by_cases h : (G e).1 = (G e).2
    · rw [h]
    · have ha : (simpleModel G).Adj (G e).1 (G e).2 := by
        apply (fromEdgeSet_adj _).mpr; exact ⟨⟨e,rfl⟩,h⟩
      exact decide_eq_decide.mpr ⟨fun p => p.trans ha.reachable, fun p => p.trans ha.symm.reachable⟩
  have := conn col (fun e _ _ _ => align e) a trivial b trivial
  simpa [col,Reachable.refl] using this.symm

private theorem walkColour {H : SimpleGraph V} {v w : V} (p : H.Walk v w) (c : V → Bool)
    (align : ∀ a b, s(a,b) ∈ p.edges → c a = c b) (a : V) (ha : a ∈ p.support) : c a = c v := by
  induction p with
  | nil => simpa using congrArg c (by simpa using ha : a = _)
  | @cons u t w adj p ih =>
    rcases List.mem_cons.mp ha with rfl|ht
    · rfl
    · exact (ih (fun a b h => align a b (List.mem_cons_of_mem _ h)) ht).trans
        (align u t (List.mem_cons_self)).symm

variable {m n : ℕ} (G : Edges m n)

noncomputable def sourceLabels (c : Finset (Edge n)) : Finset (Fin m) :=
  univ.filter (fun e => edgeLabel G e ∈ c)

theorem image_sourceLabels (hl : ∀ e, (G e).1 ≠ (G e).2) {c : Finset (Edge n)}
    (hc : c ⊆ (simpleModel G).edgeFinset) :
    (sourceLabels G c).image (edgeLabel G) = c := by
  ext e
  simp only [sourceLabels,mem_image,mem_filter,mem_univ,true_and]
  refine ⟨fun ⟨f,hm,eq⟩ => eq ▸ hm,fun he => ?_⟩
  obtain ⟨f,rfl⟩ := (model_edgeSet G hl) ▸ mem_edgeFinset.mp (hc he)
  exact ⟨f,he,rfl⟩

theorem sourceLabels_cycle (hl : ∀ e, (G e).1 ≠ (G e).2) (hi : Function.Injective (edgeLabel G))
    {c : Finset (Edge n)} (hc : c ∈ cycleSets (simpleModel G)) :
    sourceLabels G c ∈ cycles G := by
  obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets _).mp hc
  let S := sourceLabels G p.edges.toFinset
  have hs (e : Fin m) : e ∈ S ↔ edgeLabel G e ∈ p.edges := by simp [S,sourceLabels]
  have imageEq := image_sourceLabels G hl (mem_powerset.mp (mem_filter.mp hc).1)
  change S.image (edgeLabel G) = p.edges.toFinset at imageEq
  have align {c : Fin n → Bool} (h : ∀ e ∈ S, c (G e).1 = c (G e).2) :
      ∀ a b, s(a,b) ∈ p.edges → c a = c b := by
    intro a b hab
    obtain ⟨e,he,eq⟩ := mem_image.mp (imageEq ▸ List.mem_toFinset.mpr hab)
    rcases Sym2.mk_eq_mk_iff.mp (show s((G e).1,(G e).2) = s((a,b).1,(a,b).2) from eq) with h₁|h₂
    · simpa [h₁] using h e he
    · simpa [h₂] using (h e he).symm
  have inSupport {e} (he : e ∈ S) : (G e).1 ∈ p.support :=
    Walk.mem_support_iff_exists_mem_edges.mpr (.inr ⟨edgeLabel G e,(hs e).mp he,Sym2.mem_mk_left ..⟩)
  apply mem_filter.mpr
  refine ⟨mem_univ _, (cycleSet_iff ..).mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · obtain ⟨e,he⟩ := cycle_nonempty _ hc
    obtain ⟨f,hf,-⟩ := mem_image.mp (imageEq ▸ he)
    exact ⟨f,hf⟩
  · intro col h e he f hf
    exact (walkColour p col (align h) _ (inSupport he)).trans
      (walkColour p col (align h) _ (inSupport hf)).symm
  · intro w
    let H := p.toSubgraph.spanningCoe
    have hEdges : H.edgeFinset = p.edges.toFinset := by
      apply Finset.coe_inj.mp
      rw [SimpleGraph.coe_edgeFinset,Walk.coe_edges_toFinset,Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph]
    have hdegree : degree G S w = H.degree w := by
      have entry (e : Fin m) :
          ((if (G e).1 = w then 1 else 0) + (if (G e).2 = w then 1 else 0) : ℕ) =
          if w ∈ edgeLabel G e then 1 else 0 := by
        have := hl e
        simp only [edgeLabel,Sym2.mem_iff]
        split_ifs <;> grind
      simp only [degree,entry,sum_boole,Nat.cast_id]
      rw [← H.card_incidenceFinset_eq_degree, H.incidenceFinset_eq_filter, hEdges,← imageEq,
        filter_image]
      exact (card_image_of_injective _ hi).symm
    rw [hdegree,← H.ncard_neighborSet]
    by_cases hv : w ∈ p.support
    · exact Or.inr (hp.ncard_neighborSet_toSubgraph_eq_two hv)
    · left
      suffices h : H.neighborSet w = ∅ by simp [h]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w' h
      exact hv (Walk.mem_support_of_adj_toSubgraph h)

end DistinctCycleLengths.Mesh.Subdivision
