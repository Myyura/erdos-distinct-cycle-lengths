module
public import DistinctCycleLengths.RigidApexPairs

/-! The strong disjoint-edge invariant through a three-spoke extension,
and its termination on the host graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
namespace LinkModel
variable {F : Skeleton} (M : LinkModel F)

theorem full_segment_incidence (full : Function.Surjective M.edge) (s : Seg M.inner)
    (v : M.verts) (inc : v∈M.label s.1) : M.vertex (.inl v)∈(M.edge s).val := by
  obtain ⟨i,t⟩ := s
  have short := M.full_short full i
  have tz : t=0 := Fin.ext (by have := t.isLt;change t.val=0;omega)
  have tl : t=Fin.last (M.inner i) := Fin.ext (by simp [tz,short])
  rw [←M.incidence]
  rcases Sym2.mem_iff.mp inc with eq|eq
  · apply Sym2.mem_iff.mpr (Or.inl ?_);simp [segments,tz,eq]
  · apply Sym2.mem_iff.mpr (Or.inr ?_);simp [segments,tl,eq]

theorem strong_host_pair {e f : F.Edge} (full : Function.Surjective M.edge)
    (apart : disjointEdges F.graph e f) (prior : M.PairProperty e f) :
    sizeRank F.graph-1≤(cyclePairs (ends F.graph) e f).card := by
  obtain ⟨p,rfl⟩ := full e
  obtain ⟨q,rfl⟩ := full f
  have sep : M.Separate p.1 q.1 := fun v hp hq =>
    apart _ (M.full_segment_incidence full p v hp) (M.full_segment_incidence full q v hq)
  have bound := prior p q rfl rfl sep
  rw [M.excess_full full] at bound
  have count := card_le_card (filter_subset (fun c => ∀ z∈c,z∈Set.range M.edge) (cyclePairs (ends F.graph) (M.edge p) (M.edge q)))
  change (M.drawnPairs (M.edge p) (M.edge q)).card≤_ at count
  have rankEq := rank_eq_cast F.graph F.rigid
  change (F.graph.edgeFinset.card:ℤ)-Fintype.card (Fin F.n)+1=(sizeRank F.graph:ℤ) at rankEq
  rw [Fintype.card_fin] at rankEq
  omega

variable {M} (C : M.Claw)

theorem Claw.strong_preserve (triple : ThreeEdgeTheorem) (simple : M.Simple) (p q : Seg M.inner)
    (prior : M.PairProperty (M.edge p) (M.edge q)) : C.model.PairProperty (M.edge p) (M.edge q) := by
  let t := C.prior p
  let u := C.prior q
  intro t' u' ht hu apart
  obtain rfl : t'=t := C.model.edge.injective ht
  obtain rfl : u'=u := C.model.edge.injective hu
  have old : M.Separate p.1 q.1 := by
    intro v hp hq
    apply apart (some v)
    · exact Sym2.mem_map.mpr ⟨v,hp,rfl⟩
    · exact Sym2.mem_map.mpr ⟨v,hq,rfl⟩
  have start := prior p q rfl rfl old
  by_contra! few
  change ((C.model.drawnPairs (C.model.edge t) (C.model.edge u)).card:ℤ)<C.model.excess at few
  let emb : Fin 3 ↪ C.model.links := ⟨Sum.inr,Sum.inr_injective⟩
  let R := univ.map emb
  have three : R.card=3 := by simp [R]
  have touch (i) (hi : i∈R) : none∈C.model.label i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi;exact Sym2.mem_mk_left ..
  have fresh (i) (hi : i∈R) : i≠t.1 ∧ i≠u.1 ∧ C.model.NewLink M i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi;exact ⟨Sum.inr_ne_inl,Sum.inr_ne_inl,C.new_leg j⟩
  have more := M.two_more C.model triple (C.simple simple) C.old_edges t u apart few R three.ge none touch fresh
  change (M.drawnPairs (M.edge p) (M.edge q)).card+2≤(C.model.drawnPairs (M.edge p) (M.edge q)).card at more
  change ((C.model.drawnPairs (M.edge p) (M.edge q)).card:ℤ)<C.model.excess at few
  have := C.excess
  omega

end LinkModel

theorem independent_pair_of_single
    (single : ∀ {F : Skeleton} {M : LinkModel F} (E : M.Ear),M.Simple → E.extended.Simple →
      ∀p q : Seg M.inner,M.PairProperty (M.edge p) (M.edge q) → E.extended.PairProperty (M.edge p) (M.edge q)) :
    IndependentPairBound := by
  intro F e f apart
  let gap (N : LinkModel F) := Fintype.card F.Edge - Fintype.card (Seg N.inner)
  have run : ∀ k : ℕ,∀ N : LinkModel F,gap N=k → N.Simple → e∈Set.range N.edge → f∈Set.range N.edge →
      N.PairProperty e f → sizeRank F.graph-1≤(cyclePairs (ends F.graph) e f).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro N eq raw pe pf score
      by_cases full : Function.Surjective N.edge
      · exact N.strong_host_pair full apart score
      have next (P : LinkModel F) (ps : P.Simple) (old : Set.range N.edge⊆Set.range P.edge)
          (inc : Fintype.card (Seg N.inner)<Fintype.card (Seg P.inner)) (bound : P.PairProperty e f) :
          sizeRank F.graph-1≤(cyclePairs (ends F.graph) e f).card := by
        have cap := Fintype.card_le_of_injective P.edge P.edge.injective
        have smaller : gap P<k := by rw [←eq];dsimp [gap];omega
        exact ih (gap P) smaller P rfl ps (old pe) (old pf) bound
      obtain ⟨p,rfl⟩ := pe;obtain ⟨q,rfl⟩ := pf
      rcases LinkModel.simple_start raw full with ⟨E,safe⟩|⟨short,miss⟩
      · exact next E.extended safe E.old_edges E.size_increases (single E raw safe p q score)
      · obtain ⟨C⟩ := N.has_claw short miss
        exact next C.model (C.simple raw) C.old_edges C.size_increases (C.strong_preserve lovasz_three_edges raw p q score)
  obtain ⟨T,both⟩ := tripod_with_pair F e f apart
  obtain ⟨C⟩ := T.exists_cross
  exact run _ C.model rfl C.simple C.contains_mark (C.includes_theta both) (C.property e f)

end DistinctCycleLengths.RigidApex
