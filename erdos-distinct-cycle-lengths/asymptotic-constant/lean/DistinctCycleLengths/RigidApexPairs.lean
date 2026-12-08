module
public import DistinctCycleLengths.RigidClawGrowth
public import DistinctCycleLengths.RigidThreeEdges

/-! The weak independent-edge bound used in Lemma 4.1. Start with a
marked K₄ subdivision and extend inside the specified host until every
edge is covered. The number of missing host edges strictly decreases. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

theorem LinkModel.finish_pair {F : Skeleton} (M : LinkModel F) (simple : M.Simple) (e f : F.Edge)
    (he : e∈Set.range M.edge) (hf : f∈Set.range M.edge) (prior : M.AmbientProperty e f) :
    apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card := by
  let gap (N : LinkModel F) := Fintype.card F.Edge - Fintype.card (Seg N.inner)
  have triple : ThreeEdgeTheorem := lovasz_three_edges
  suffices run : ∀ k : ℕ,∀ N : LinkModel F,gap N=k → N.Simple → e∈Set.range N.edge → f∈Set.range N.edge →
      N.AmbientProperty e f → apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card by
    exact run _ M rfl simple he hf prior
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro N eq raw pe pf score
    by_cases full : Function.Surjective N.edge
    · exact N.weak_host_pair full score
    have next (P : LinkModel F) (ps : P.Simple) (old : Set.range N.edge⊆Set.range P.edge)
        (inc : Fintype.card (Seg N.inner)<Fintype.card (Seg P.inner)) (bound : P.AmbientProperty e f) :
        apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card := by
      have cap := Fintype.card_le_of_injective P.edge P.edge.injective
      have smaller : gap P<k := by rw [←eq];dsimp [gap];omega
      exact ih (gap P) smaller P rfl ps (old pe) (old pf) bound
    obtain ⟨p,p_e⟩ := pe;obtain ⟨q,q_f⟩ := pf
    have pre : N.AmbientProperty (N.edge p) (N.edge q) := by rwa [p_e,q_f]
    rcases simple_start raw full with ⟨E,safe⟩|⟨short,miss⟩
    · apply next E.extended safe E.old_edges E.size_increases
      rw [←p_e,←q_f];exact E.preserve triple safe p q pre
    · obtain ⟨C⟩ := N.has_claw short miss
      apply next C.model (C.simple raw) C.old_edges C.size_increases
      rw [←p_e,←q_f];exact C.preserve triple raw p q pre

theorem independent_apex_pairs (F : Skeleton) (e f : F.Edge) (apart : disjointEdges F.graph e f) :
    apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card := by
  obtain ⟨T,both⟩ := tripod_with_pair F e f apart
  obtain ⟨C⟩ := T.exists_cross
  have he := C.contains_mark
  have hf := C.includes_theta both
  apply C.model.finish_pair C.simple e f he hf
  exact C.model.ambient_of_weak C.simple (C.model.weak_of_property C.simple _ _ he hf (C.property e f))

end DistinctCycleLengths.RigidApex
