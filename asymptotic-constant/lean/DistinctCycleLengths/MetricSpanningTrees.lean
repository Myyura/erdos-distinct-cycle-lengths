module

public import DistinctCycleLengths.MetricGraphModel
public import DistinctCycleLengths.EvenCircuits

/-! Spanning trees and fundamental cycles of a labelled multigraph.
Connectivity is tested on all vertices. Parallel edge labels are distinct and
a loop cannot occur in a tree. -/
@[expose] public section
namespace DistinctCycleLengths.MetricTrees
open SimpleGraph Finset Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical symmDiff
noncomputable section
variable {m n : ℕ} (G : Edges m n)

def skeleton (T : Finset (Fin m)) : SimpleGraph (Fin n) := fromEdgeSet (T.image (edgeLabel G) : Set _)

def spans (T : Finset (Fin m)) := VertexConnected G (fun _ => True) (· ∈ T)

def trees : Finset (Finset (Fin m)) := univ.filter fun T => spans G T ∧ T.card+1 = n

def unicyclic : Finset (Finset (Fin m)) := univ.filter fun U => spans G U ∧ U.card = n

@[simp] theorem mem_trees {T} : T ∈ trees G ↔ spans G T ∧ T.card+1 = n := by simp [trees]
@[simp] theorem mem_unicyclic {U} : U ∈ unicyclic G ↔ spans G U ∧ U.card = n := by simp [unicyclic]

theorem spans_mono {S T} (hs : spans G S) (h : S ⊆ T) : spans G T :=
  ⟨hs.1,fun c a => hs.2 c (fun e he => a e (h he))⟩

theorem spans_iff (T) : spans G T ↔ (skeleton G T).Connected := by
  constructor
  · rintro ⟨⟨v,-⟩,conn⟩
    let : Nonempty (Fin n) := ⟨v⟩
    constructor
    intro a b
    let col (v : Fin n) := decide ((skeleton G T).Reachable a v)
    have align (e) (he : e ∈ T) : col (G e).1 = col (G e).2 := by
      by_cases h : (G e).1 = (G e).2
      · rw [h]
      · have adj : (skeleton G T).Adj (G e).1 (G e).2 :=
          (fromEdgeSet_adj _).mpr ⟨mem_image_of_mem _ he,h⟩
        exact decide_eq_decide.mpr ⟨fun p => p.trans adj.reachable,fun p => p.trans adj.symm.reachable⟩
    simpa [col,Reachable.refl] using (conn col (fun e he _ _ => align e he) a trivial b trivial).symm
  · intro hc
    obtain ⟨v⟩ := hc.nonempty
    refine ⟨⟨v,trivial⟩,?_⟩
    intro col h a _ b _
    obtain ⟨p⟩ := hc.preconnected a b
    induction p with
    | nil => rfl
    | @cons a b v adj p ih =>
      apply Eq.trans _ ih
      obtain ⟨e,he,eq⟩ := mem_image.mp (fromEdgeSet_adj _ |>.mp adj).1
      rcases Sym2.eq_iff.mp eq with ⟨left,right⟩|⟨right,left⟩
      · simpa [← left,← right] using h e he trivial trivial
      · simpa [← left,← right] using (h e he trivial trivial).symm

theorem skeleton_edges_subset (T) : (skeleton G T).edgeFinset ⊆ T.image (edgeLabel G) := by
  intro z hz
  have := mem_edgeFinset.mp hz
  rw [skeleton,edgeSet_fromEdgeSet] at this
  exact this.1

theorem spans_size {T} (h : spans G T) : n ≤ T.card + 1 := by
  have card := ((spans_iff G T).mp h).card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,← SimpleGraph.edgeFinset_card] at card
  have h₁ := card_le_card (skeleton_edges_subset G T)
  have h₂ := card_image_le (s := T) (f := edgeLabel G)
  omega

theorem erase_cycle_spans {T c} (ht : spans G T) (hc : c ∈ cycles G)
    (hsub : c ⊆ T) {e} (he : e ∈ c) : spans G (T.erase e) := by
  refine ⟨ht.1,?_⟩
  intro col h
  apply ht.2 col
  intro f hf _ _
  by_cases fe : f = e
  · subst f
    let b (v : Fin n) : ZMod 2 := if col v then 1 else 0
    have circ := (circuit_iff.mpr ((mem_cycles_iff ..).mp hc)).2.1 b
    unfold moment at circ
    rw [sum_eq_single e] at circ
    · by_cases h₁ : col (G e).1 <;> by_cases h₂ : col (G e).2 <;> simp_all [b]
    · intro f' hf' hn
      have aligned := h f' (mem_erase.mpr ⟨hn,hsub hf'⟩) trivial trivial
      simp only [b,aligned,ZModModule.add_self]
    · exact fun hn => (hn he).elim
  · exact h f (mem_erase.mpr ⟨fe,hf⟩) trivial trivial

theorem no_tree_cycle {T c} (ht : T ∈ trees G) (hc : c ∈ cycles G) : ¬ c ⊆ T := by
  rintro hs
  obtain ⟨e,he⟩ := ((mem_cycles_iff ..).mp hc).1.1
  obtain ⟨conn,card⟩ := (mem_trees G).mp ht
  have small := spans_size G (erase_cycle_spans G conn hc hs he)
  rw [card_erase_of_mem (hs he)] at small
  have pos := card_pos.mpr (show T.Nonempty from ⟨e,hs he⟩)
  omega

theorem even_contains_cycle {T} (he : EvenEdges G T) (hne : T.Nonempty) :
    ∃ c ∈ cycles G, c ⊆ T := by
  let good := T.powerset.filter (fun c => c.Nonempty ∧ EvenEdges G c)
  have hh : T ∈ good := by simp [good,hne,he]
  obtain ⟨c,hc,hmin⟩ := exists_min_image good card ⟨T,hh⟩
  obtain ⟨sub,ne,ev⟩ := mem_filter.mp hc
  refine ⟨c,(mem_cycles_iff ..).mpr (minimal_cycle ⟨ne,ev,?_⟩),mem_powerset.mp sub⟩
  intro s hsc hes
  by_cases e : s = ∅
  · exact Or.inl e
  · right
    apply eq_of_subset_of_card_le hsc
    exact hmin s (mem_filter.mpr ⟨mem_powerset.mpr (hsc.trans (mem_powerset.mp sub)),
      nonempty_iff_ne_empty.mpr e,hes⟩)

theorem tree_independent {T} (ht : T ∈ trees G) : Independent G T := by
  intro c sub ev
  by_contra! nonempty
  obtain ⟨s,hs,hsc⟩ := even_contains_cycle G ev nonempty
  exact no_tree_cycle G ht hs (hsc.trans sub)

theorem exists_tree_subset {A} (ha : spans G A) : ∃ T ∈ trees G, T ⊆ A := by
  let good := A.powerset.filter (spans G)
  have hh : A ∈ good := by simp [good,ha]
  obtain ⟨T,hT,hmin⟩ := exists_min_image good card ⟨A,hh⟩
  obtain ⟨st,ht⟩ := mem_filter.mp hT
  have ind : Independent G T := by
    intro c hct ev
    by_contra! ne
    obtain ⟨s,hs,hsc⟩ := even_contains_cycle G ev ne
    obtain ⟨e,he⟩ := ((mem_cycles_iff ..).mp hs).1.1
    have heT := hct (hsc he)
    have ple := hmin (T.erase e) (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans (mem_powerset.mp st)),erase_cycle_spans G ht hs (hsc.trans hct) he⟩)
    exact (card_erase_lt_of_mem heT).not_ge ple
  obtain ⟨v,-⟩ := ht.1
  have size := independent_card (G := G) (U := univ) (subset_univ _) (mem_univ v) ind
  simp only [card_univ,Fintype.card_fin] at size
  have hn := v.isLt
  exact ⟨T,(mem_trees G).mpr ⟨ht,by have := spans_size G ht; omega⟩,mem_powerset.mp st⟩

theorem tree_exchange_cycle {T} (ht : T ∈ trees G) {e} (he : e ∉ T) :
    ∃! c : Finset (Fin m), c ∈ cycles G ∧ c \ T = {e} := by
  obtain ⟨v,-⟩ := ((mem_trees G).mp ht).1.1
  have fail : ¬Independent G (insert e T) := by
    intro hi
    have := independent_card (G := G) (U := univ) (subset_univ _) (mem_univ v) hi
    simp only [card_univ,Fintype.card_fin,card_insert_of_notMem he] at this
    have card := ((mem_trees G).mp ht).2
    omega
  unfold Independent at fail
  push Not at fail
  obtain ⟨s,hs,ev,hne⟩ := fail
  obtain ⟨c,hc,hcs⟩ := even_contains_cycle G ev hne
  have ch : c \ T = {e} := by
    have hn := no_tree_cycle G ht hc
    obtain ⟨f,hf,hfT⟩ := not_subset.mp hn
    have fe := (mem_insert.mp (hs (hcs hf))).resolve_right hfT
    subst f
    ext a
    simp only [mem_sdiff,mem_singleton]
    exact ⟨fun h => (mem_insert.mp (hs (hcs h.1))).resolve_right h.2,fun eq => eq ▸ ⟨hf,he⟩⟩
  refine ⟨c,⟨hc,ch⟩,?_⟩
  rintro c' ⟨hc',ch'⟩
  have ev' : EvenEdges G (c' ∆ c) := by
    intro w
    rw [boundary_symmetric_difference,(cycle_minimal ((mem_cycles_iff ..).mp hc')).2.1 w,
      (cycle_minimal ((mem_cycles_iff ..).mp hc)).2.1 w,zero_add]
  apply symmDiff_eq_empty.mp
  apply tree_independent G ht _ _ ev'
  intro f hf
  by_contra hn
  have same : f ∈ c' ↔ f ∈ c := by
    have eq := ch'.trans ch.symm
    have hh : f ∈ c' \ T ↔ f ∈ c \ T := by rw [eq]
    simpa [hn] using hh
  rcases mem_symmDiff.mp hf with h|h
  · exact h.2 (same.mp h.1)
  · exact h.2 (same.mpr h.1)

end
end DistinctCycleLengths.MetricTrees
