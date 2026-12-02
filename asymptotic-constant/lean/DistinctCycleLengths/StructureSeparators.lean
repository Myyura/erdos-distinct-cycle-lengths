module
public import DistinctCycleLengths.TwoTreesZero

/-! Rank changes at an edge partition. All components are computed from the
endpoint relation, including isolated vertices in the chosen vertex sets. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees
open scoped Classical

variable {E V : Type*} [DecidableEq E] [DecidableEq V] {G : E → V × V}

/-- A subgraph with original edge and vertex labels. -/
structure Part (G : E → V × V) where
  edges : Finset E
  verts : Finset V
  inside : ∀ e ∈ edges, (G e).1 ∈ verts ∧ (G e).2 ∈ verts

def Part.ends (P : Part G) (e : P.edges) : ↥P.verts × ↥P.verts :=
  (⟨(G e.val).1,(P.inside e.val e.property).1⟩,⟨(G e.val).2,(P.inside e.val e.property).2⟩)

def Part.union (P R : Part G) : Part G where
  edges := P.edges ∪ R.edges
  verts := P.verts ∪ R.verts
  inside e he := by
    rcases mem_union.mp he with a|b
    · exact ⟨mem_union_left _ (P.inside e a).1,mem_union_left _ (P.inside e a).2⟩
    · exact ⟨mem_union_right _ (R.inside e b).1,mem_union_right _ (R.inside e b).2⟩

def Part.cc (P : Part G) := Nat.card (Components P.ends)
def Part.rank (P : Part G) : ℤ := (P.edges.card : ℤ) - P.verts.card + P.cc

private def into {P R : Part G} (edges : P.edges ⊆ R.edges) (verts : P.verts ⊆ R.verts) :
    Components P.ends → Components R.ends :=
  Quot.lift (fun x : ↥P.verts => cl R.ends ⟨x.val,verts x.property⟩) (by
    rintro _ _ ⟨e,rfl,rfl⟩
    exact Quot.sound ⟨⟨e.val,edges e.property⟩,rfl,rfl⟩)

private def join (P R : Part G) :
    Components P.ends ⊕ Components R.ends → Components (P.union R).ends :=
  Sum.elim (into (subset_union_left : P.edges ⊆ P.edges ∪ R.edges) subset_union_left)
    (into (subset_union_right : R.edges ⊆ P.edges ∪ R.edges) subset_union_right)

private theorem onto (P R : Part G) : Function.Surjective (join P R) := by
  intro z
  induction z using Quot.inductionOn with
  | h v =>
    rcases mem_union.mp v.property with h|h
    · exact ⟨.inl (cl P.ends ⟨v.val,h⟩),rfl⟩
    · exact ⟨.inr (cl R.ends ⟨v.val,h⟩),rfl⟩

private theorem identifies (P R : Part G) (hv : (P.verts ∩ R.verts).Nonempty) :
    ¬Function.Injective (join P R) := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨hp,hr⟩ := mem_inter.mp hv
  intro h
  have eq : join P R (.inl (cl P.ends ⟨v,hp⟩)) = join P R (.inr (cl R.ends ⟨v,hr⟩)) := rfl
  exact nomatch h eq

theorem partition_components (P R : Part G) : (P.union R).cc ≤ P.cc+R.cc ∧
    ((P.verts ∩ R.verts).Nonempty → (P.union R).cc < P.cc+R.cc) := by
  let := componentFintype P.ends
  let := componentFintype R.ends
  have h := Nat.card_le_card_of_surjective _ (onto P R)
  rw [Nat.card_sum] at h
  refine ⟨h,?_⟩
  intro non
  by_contra! rev
  apply identifies P R non
  exact ((onto P R).bijective_of_nat_card_le (by rwa [Nat.card_sum])).1

/-- Identifying k shared vertices increases rank by at most k-1: the
first identification between the two disjoint graphs joins components. -/
theorem partition_rank (P R : Part G) (hedge : Disjoint P.edges R.edges) :
    (P.union R).rank ≤ P.rank + R.rank + ((P.verts ∩ R.verts).card - 1 : ℕ) := by
  have e := card_union_of_disjoint hedge
  have v := card_union_add_card_inter P.verts R.verts
  obtain ⟨h,h'⟩ := partition_components P R
  unfold Part.rank
  change ((P.edges ∪ R.edges).card : ℤ) - (P.verts ∪ R.verts).card + (P.union R).cc ≤ _
  by_cases hv : (P.verts ∩ R.verts).Nonempty
  · have hl := h' hv
    have hc := hv.card_pos
    omega
  · have hc := not_nonempty_iff_eq_empty.mp hv
    rw [hc] at v ⊢
    simp only [card_empty] at v ⊢
    omega

/-- Exact rank-additivity inequality used when opening a two-vertex
separation, independently of any connectivity assumptions on the pieces. -/
theorem rank_two_separator (P R : Part G) (he : Disjoint P.edges R.edges)
    (h : (P.verts ∩ R.verts).card ≤ 2) : (P.union R).rank ≤ P.rank + R.rank + 1 := by
  have := partition_rank P R he
  omega

end DistinctCycleLengths.Structure
