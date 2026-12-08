module

public import DistinctCycleLengths.CutoffPartComponents
public import DistinctCycleLengths.CutoffThreshold

/-! Exact decomposition of an arbitrary partition side into its cyclic
blocks. Disconnected sides and isolated vertices use the component term
in the integer rank, so both sides of a balanced cut retain the rank
guarantees in the original statement. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision BlockSplit Structure TwoTrees MetricTrees
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} {G : Edges m n} (P : Part G)
attribute [local instance] fibreType

def componentPieces (q : Component P) := decomposeSet G (fibreE P q) (fibreV P q) (fibre_inside P q) (fibre_nonempty P q)
def partPieces := univ.biUnion (componentPieces P)

theorem component_ranks (q : Component P) :
    (∑ p ∈ componentPieces P q, (pieceRank G p:ℤ)) = ((fibreE P q).card:ℤ)+1-(fibreV P q).card := by
  obtain ⟨sep,inc,bound⟩ := decomposition_bounds G (fibreE P q) (fibreV P q) (fibre_inside P q) (fibre_nonempty P q)
  have conn := fibre_spans P q
  have paid := subgraph_rank_resources G (fibre_inside P q) conn _ sep inc
  have size := spans_size _ conn
  simp only [card_univ,Fintype.card_fin] at size
  have eq := le_antisymm paid bound
  change (∑ p ∈ componentPieces P q,pieceRank G p) = (fibreE P q).card+1-(fibreV P q).card at eq
  rw [← Nat.cast_sum,eq,Nat.cast_sub size,Nat.cast_add,Nat.cast_one]

theorem partPieces_spec : Separate G (partPieces P) ∧ (∀ p ∈ partPieces P, edges G p ⊆ P.edges) ∧
    (∑ p ∈ partPieces P,(pieceRank G p:ℤ)) = P.rank := by
  have sp (q) := decomposition_bounds G (fibreE P q) (fibreV P q) (fibre_inside P q) (fibre_nonempty P q)
  have cross {i j : Component P} (ne : i≠j) {a b} (ha : a ∈ componentPieces P i) (hb : b ∈ componentPieces P j) :
      Disjoint (edges G a) (edges G b) := (fibre_edges_disjoint P ne).mono ((sp i).2.1 a ha) ((sp j).2.1 b hb)
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb ne
    obtain ⟨i,_,ha⟩ := mem_biUnion.mp ha
    obtain ⟨j,_,hb⟩ := mem_biUnion.mp hb
    by_cases same : i=j
    · subst j; exact (sp i).1 a ha b hb ne
    · exact cross same ha hb
  · intro a ha
    obtain ⟨i,_,ha⟩ := mem_biUnion.mp ha
    exact ((sp i).2.1 a ha).trans (filter_subset ..)
  · have ds {i j : Component P} (ne : i≠j) : Disjoint (componentPieces P i) (componentPieces P j) :=
      disjoint_left.mpr fun a ha hb => a.property.1.ne_empty (disjoint_self.mp (cross ne ha hb))
    unfold partPieces
    rw [sum_biUnion (fun i _ j _ ne => ds ne)]
    simp_rw [component_ranks P]
    rw [sum_sub_distrib,sum_add_distrib]
    simp only [← Nat.cast_sum,sum_const,nsmul_eq_mul,card_univ,mul_one]
    obtain ⟨es,vs⟩ := fibre_sizes P
    rw [es,vs]
    change (P.edges.card:ℤ)+Fintype.card (Component P)-P.verts.card = (P.edges.card:ℤ)-P.verts.card+Nat.card (Component P)
    rw [Nat.card_eq_fintype_card]; ring

end
end DistinctCycleLengths.Mesh.Cutoff
