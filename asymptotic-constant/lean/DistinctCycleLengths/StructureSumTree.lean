module
public import DistinctCycleLengths.StructureSplitting

/-! Every finite biconnected edge-labelled graph admits a recursive two-sum
decomposition. The terminal underlying simple graphs are complete graphs on
at most three vertices or genuinely three-vertex-connected graphs.
Individual edge labels, including parallel edges, are retained throughout. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex
open scoped Classical
universe u v
variable {E : Type u} {V : Type v} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {G : E → V × V}

omit [DecidableEq E] in
theorem small_complete (hg : BiconnectedOn G univ univ) (small : Fintype.card V ≤ 3) :
    underlying G = ⊤ := by
  classical
  ext x y
  change (underlying G).Adj x y ↔ x ≠ y
  refine ⟨fun h => h.1,?_⟩
  intro ne
  by_contra no
  let r := (univ : Finset V) \ {x,y}
  have left (v : V) : v ∉ r ↔ v=x ∨ v=y := by simp [r]; tauto
  have hr : r.card ≤ 1 := by
    have eq := card_sdiff_add_card_eq_card (show ({x,y}:Finset V) ⊆ univ from subset_univ _)
    simp [r,ne] at eq ⊢
    omega
  have some_r : ∃ z : Option V, ∀ v, alive z v ↔ v ∉ r := by
    by_cases zero : r.card = 0
    · exact ⟨none,by simp [alive,card_eq_zero.mp zero]⟩
    · obtain ⟨k,hk⟩ := card_eq_one.mp (show r.card=1 by omega)
      exact ⟨some k,by simp [alive,hk]⟩
  obtain ⟨z,hz⟩ := some_r
  let c (w : V) : Bool := decide (w=x)
  have col (e : E) (u : alive z (G e).1) (v : alive z (G e).2) : c (G e).1=c (G e).2 := by
    rcases (left _).mp ((hz _).mp u) with s|s <;> rcases (left _).mp ((hz _).mp v) with t|t
    · rw [s,t]
    · exact False.elim (no ⟨ne,e,Or.inl (Prod.ext s.symm t.symm)⟩)
    · exact False.elim (no ⟨ne,e,Or.inr (Prod.ext t.symm s.symm)⟩)
    · rw [s,t]
  have eq := (hg z).2 c (fun e _ h₁ h₂ => col e h₁.2 h₂.2)
    x ⟨mem_univ _,(hz _).mpr ((left _).mpr (Or.inl rfl))⟩
    y ⟨mem_univ _,(hz _).mpr ((left _).mpr (Or.inr rfl))⟩
  simp [c,ne.symm] at eq

/-- Every cut in the tree comes with the original edge partition, precisely two
common vertices, one fresh virtual edge on each side and strict size decrease. -/
inductive TwoSumTree : {E : Type u} → {V : Type v} → [Fintype E] → [Fintype V] →
    [DecidableEq E] → [DecidableEq V] → (E → V × V) → Prop where
  | small {A : Type u} {W : Type v} [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W]
      {G : A → W × W} : BiconnectedOn G univ univ → Fintype.card W ≤ 3 →
      underlying G = ⊤ → TwoSumTree G
  | rigid {A : Type u} {W : Type v} [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W]
      {G : A → W × W} : BiconnectedOn G univ univ → VertexConnectivity (underlying G) 3 →
      TwoSumTree G
  | split {A : Type u} {W : Type v} [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W]
      {G : A → W × W} (D : TwoSplit G) : TwoSumTree D.leftEnds → TwoSumTree D.rightEnds →
      TwoSumTree G

theorem two_sum_decomposition (hg : BiconnectedOn G univ univ) : @TwoSumTree E V _ _ _ _ G := by
  classical
  suffices h : ∀ k : ℕ, ∀ {E : Type u} {V : Type v} [Fintype E] [Fintype V]
      [DecidableEq E] [DecidableEq V] (g : E → V × V),
      Fintype.card V=k → BiconnectedOn g univ univ → TwoSumTree g by exact h _ G rfl hg
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro E V _ _ _ _ g hk hg
    by_cases small : Fintype.card V ≤ 3
    · exact .small hg small (small_complete hg small)
    rcases split_or_rigid hg (by omega) with hd|rigid
    · obtain ⟨d⟩ := hd
      obtain ⟨left,right⟩ := d.children hg
      apply TwoSumTree.split d
      · exact ih _ (by simpa [← hk] using d.leftSmall) _ rfl left
      · exact ih _ (by simpa [← hk] using d.rightSmall) _ rfl right
    · exact .rigid hg rigid

namespace TwoSplit
/-- The connected Euler ranks of the augmented sides sum to one more than
the rank of the original graph. This identity telescopes on the split tree. -/
theorem euler_rank (D : TwoSplit G) :
    ((Fintype.card (Option ↥D.left.edges) : ℤ) - Fintype.card ↥D.left.verts + 1) +
    ((Fintype.card (Option ↥D.right.edges) : ℤ) - Fintype.card ↥D.right.verts + 1) =
    ((Fintype.card E : ℤ) - Fintype.card V + 1) + 1 := by
  have es := card_union_of_disjoint D.disjoint
  rw [D.edgeCover,card_univ] at es
  have vs := card_union_add_card_inter D.left.verts D.right.verts
  rw [D.cover,D.shared,card_univ,card_pair D.distinct] at vs
  simp only [Fintype.card_option,Fintype.card_coe, Nat.cast_add, Nat.cast_one]
  omega
end TwoSplit

end DistinctCycleLengths.Structure
