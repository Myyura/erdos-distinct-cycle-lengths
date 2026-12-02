module

public import DistinctCycleLengths.RigidPathExistence

/-! # The rigid apex reduction in Section 4

All original simple edges are labelled bijectively by nonspokes or stations. The
edge/vertex injections exhibit each pruned graph as a subgraph of the original
network expansion. The theorem allows every choice of simple terminal paths.
-/

@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open DistinctCycleLengths.TwoTrees

variable {V : Type*} (G : SimpleGraph V) (v : V)
abbrev Deleted := G.induce (Off v)
abbrev ApexLabels := Labels (Deleted G v) (G.neighborSet v)

def apexSite (i : G.neighborSet v) : Off v := ⟨i.val,(G.ne_of_adj i.property).symm⟩

def vertexLabel [DecidableEq V] : Option (Off v) ≃ V where
  toFun := Option.elim' v Subtype.val
  invFun w := if h : w=v then none else some ⟨w,h⟩
  left_inv := by
    rintro (_|⟨w,hw⟩)
    · simp [Option.elim']
    · simp [Option.elim',show w ≠ v from hw]
  right_inv w := by by_cases h : w = v <;> simp [h,Option.elim']

def nonspoke (e : (Deleted G v).edgeSet) : G.edgeSet :=
  ⟨Sym2.map Subtype.val e.val, by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact he⟩

def originalEdge : ApexLabels G v → G.edgeSet
  | .inl e => nonspoke G v e
  | .inr i => ⟨s(i.val,v), (show G.Adj v i.val from i.property).symm⟩

private theorem avoids (e : (Deleted G v).edgeSet) : v ∉ (nonspoke G v e).val := by
  rintro hv
  obtain ⟨x,_,eq⟩ := Sym2.mem_map.mp hv
  exact x.property eq

private theorem labels_injective : Function.Injective (originalEdge G v) := by
  rintro (e|e) (f|f) h
  · apply congrArg Sum.inl
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  · exfalso
    apply avoids G v e
    rw [show nonspoke G v e = originalEdge G v (.inr f) from h]
    exact Sym2.mem_iff.mpr (Or.inr rfl)
  · exfalso
    apply avoids G v f
    rw [show nonspoke G v f = originalEdge G v (.inr e) from h.symm]
    exact Sym2.mem_iff.mpr (Or.inr rfl)
  · apply congrArg Sum.inr
    exact Subtype.ext (Sym2.congr_left.mp (congrArg Subtype.val h))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem labels_bijective : Function.Bijective (originalEdge G v) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨labels_injective G v,?_⟩
  have hdeg : G.degree v ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  rw [Fintype.card_sum, ← (Deleted G v).edgeFinset_card, G.card_neighborSet_eq_degree,
    ← G.edgeFinset_card, G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem skeleton_incidence (e : ApexLabels G v) :
    let p := skeleton (Deleted G v) (apexSite G v) e
    s(vertexLabel v p.1,vertexLabel v p.2) = (originalEdge G v e).val := by
  rcases e with e|i
  · have h := congrArg (Sym2.map (fun w : Off v => w.val)) (show s((ends (Deleted G v) e).1,(ends (Deleted G v) e).2) = e.val from e.val.out_eq)
    exact h
  · rfl

/-- Paper rigid-apex lemma, including the network reduction. The apex need not maximize
degree. For networks on the original edge set use `originalEdge`, whose bijectivity and
agreement with incidence are given by `labels_bijective` and `skeleton_incidence`. -/
theorem rigid_apex_reduction (h : VertexConnectivity G 3)
    {B W : ApexLabels G v → Type*} [∀ j, Fintype (B j)] [∀ j, Fintype (W j)]
    (N : (j : ApexLabels G v) → B j → External (W j) × External (W j))
    (conn : ∀ j, Whole (N j)) :
    let Y := Deleted G v
    let site := apexSite G v
    let a := rank G - G.degree v + 1
    VertexConnectivity Y 2 ∧ rank Y = a ∧ (∀ w, (Y.degree w : ℤ) ≤ 2*a) ∧
    (∃ T ≤ Y, T.IsTree) ∧ Whole (expand (skeleton Y site) N) ∧
    ∀ (T : SimpleGraph (Off v)) [DecidableRel T.Adj] (sub : T ≤ Y), T.IsTree →
      (((Y.edgeFinset \ T.edgeFinset).card : ℕ) : ℤ) = a ∧
      (∃ d : T.edgeSet → ℕ, ∀ e, Nonempty (ChosenPath (N (treeLabel sub e)) (d e))) ∧
      ∀ (d : T.edgeSet → ℕ) (p : ∀ e, ChosenPath (N (treeLabel sub e)) (d e)),
        Whole (pruned Y T site N d) ∧ Function.Injective (keepEdges sub N p) ∧
        Function.Injective (keepVertices sub N p) ∧
        (∀ e, SameEnds (onEnds (keepVertices sub N p) (pruned Y T site N d e))
          (expand (skeleton Y site) N (keepEdges sub N p e))) ∧
        labelledRank (expand (skeleton Y site) N) - labelledRank (pruned Y T site N d) =
          a + ∑ e : Y.edgeSet, labelledRank (N (.inl e)) := by
  classical
  dsimp only
  obtain ⟨hc,hr,hd,ht,omitCount⟩ := rigid_apex_skeleton G h v
  have : Nonempty (G.neighborSet v) := Fintype.card_pos_iff.mp (by
    rw [G.card_neighborSet_eq_degree]; have := degree_lower G h v; omega)
  refine ⟨hc,hr,hd,ht,expand_connected _ _ (skeleton_connected _ _ ?_ ) conn,?_⟩
  · exact connected _ (by decide : 0<2) hc
  intro T _ sub tree
  refine ⟨omitCount T tree sub,?_,?_⟩
  · choose d hd using fun e : T.edgeSet => exists_chosen_path (N (treeLabel sub e)) (conn _)
    exact ⟨d,hd⟩
  intro d p
  refine ⟨pruned_connected _ _ _ N tree d conn,keepEdges_injective sub N p,
    keepVertices_injective sub N p,keep_incidence sub _ N p,?_⟩
  rw [network_rank_loss _ _ _ N tree,hr]

end DistinctCycleLengths.RigidApex
