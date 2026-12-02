module

public import DistinctCycleLengths.HypergraphRegularization
public import DistinctCycleLengths.Vendor.HypergraphMatching.MatchingApplication
public import Mathlib.Data.Finset.Sigma

/-! Low-codegree rounding with designated saturated labels, for the
packing of subdivisions in Lemma 2.1. -/
@[expose] public section
namespace DistinctCycleLengths.HypergraphMatching
open HadwigerLean Finset
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : IndexedHypergraph V E) {r D p : ℕ} [Fact p.Prime]

def onSheet (M : Finset (Copies V E r D p)) (l : Sheet r p) : Finset E :=
  H.edges.filter fun e => Sum.inl (e,l) ∈ M

omit [Fintype E] in
theorem onSheet_matching {M : Finset (Copies V E r D p)} (hM : (regularCover H r D p).IsMatching M)
    (l : Sheet r p) : H.IsMatching (onSheet H M l) := by
  refine ⟨filter_subset ..,?_⟩
  rintro e he f hf hn
  apply Finset.disjoint_left.mpr
  intro v hve hvf
  have neq : (Sum.inl (e,l) : Copies V E r D p) ≠ Sum.inl (f,l) := by
    intro eq; exact hn (congrArg Prod.fst (Sum.inl.inj eq))
  exact Finset.disjoint_left.mp (hM.2 (mem_filter.mp he).2 (mem_filter.mp hf).2 neq)
    ((mem_sheetEdge _ l l v).mpr ⟨hve,rfl⟩) ((mem_sheetEdge _ l l v).mpr ⟨hvf,rfl⟩)

omit [Fintype E] in
theorem full_covered_onSheet {M : Finset (Copies V E r D p)} (hM : (regularCover H r D p).IsMatching M)
    {v} (hv : H.degree v = D) {l : Sheet r p} (hit : (v,l) ∈ (regularCover H r D p).covered M) :
    v ∈ H.covered (onSheet H M l) := by
  obtain ⟨edge,hm,he⟩ := mem_biUnion.mp hit
  rcases edge with ⟨e,s⟩|a
  · obtain ⟨ve,rfl⟩ := (mem_sheetEdge _ s l v).mp he
    have active := ((mem_product.mp (inl_mem_disjSum.mp (hM.1 hm))).1 : e ∈ H.edges)
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨active,hm⟩,ve⟩
  · have z := ((mem_lines H a).mp (inr_mem_disjSum.mp (hM.1 hm))).2
    have eq := ((mem_lineSet a v l).mp he).1
    rw [← eq,hv,Nat.sub_self] at z
    omega

/-- A low-codegree uniform hypergraph of maximum degree D has a matching
missing at most ξ times its vertex count from any set of degree-D vertices.
Edge indices may repeat the same vertex set. -/
theorem saturate_full_degree (D B r : ℕ) (ξ : ℝ)
    (hr : 2 ≤ r) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hD : 0 < D) (hB : 1 ≤ B)
    (hsmall : (B : ℝ) ≤ Theorem2.matchingMu r ξ * D) (hu : H.IsUniform r)
    (hcap : ∀ v ∈ H.vertices, H.degree v ≤ D) (hcode : H.maxCodegree ≤ B)
    (P : Finset V) (hP : P ⊆ H.vertices) (hfull : ∀ v ∈ P, H.degree v = D) :
    ∃ M, H.IsMatching M ∧ ((P \ H.covered M).card : ℝ) ≤ ξ*H.vertices.card := by
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (max r D)
  let : Fact p.Prime := ⟨prime⟩
  let K := regularCover H r D p
  have reg (z : V × Sheet r p) (hz : z ∈ K.vertices) : K.degree z = D :=
    cover_degree H hcap z.1 (mem_product.mp hz).1 z.2
  have mu : 0 ≤ Theorem2.matchingMu r ξ := by unfold Theorem2.matchingMu; positivity
  have low (z) (hz : z ∈ K.vertices) : (1-Theorem2.matchingMu r ξ)*(D:ℝ) ≤ K.degree z := by
    rw [reg z hz]; nlinarith [mul_nonneg mu (Nat.cast_nonneg D : (0:ℝ)≤D)]
  obtain ⟨M,hM,covered⟩ := Theorem2.exists_almostPerfectMatching_of_degree_bounds K hr hξ hξ1 hD
    hB hsmall (cover_uniform H hu) (fun z hz => (reg z hz).le) low
    (cover_codegree H ((le_max_left ..).trans large) ((le_max_right ..).trans large) hB hcode)
  let missed (l : Sheet r p) := P \ H.covered (onSheet H M l)
  have sub : (K.covered M) ⊆ K.vertices := K.covered_subset_vertices hM.1
  have count : (∑ l, (missed l).card) ≤ (K.vertices \ K.covered M).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun z : (l : Sheet r p) × V => (z.2,z.1))
    · rintro ⟨l,v⟩ hz
      obtain ⟨vp,notHit⟩ := mem_sdiff.mp (mem_sigma.mp hz).2
      refine mem_sdiff.mpr ⟨mem_product.mpr ⟨hP vp,mem_univ _⟩,?_⟩
      exact fun hit => notHit (full_covered_onSheet H hM (hfull v vp) hit)
    · rintro ⟨l,v⟩ _ ⟨k,w⟩ _ eq
      cases eq; rfl
  have bound : ((K.vertices \ K.covered M).card : ℝ) ≤ ξ*K.vertices.card := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]; linarith
  have dim : K.vertices.card = H.vertices.card * Fintype.card (Sheet r p) := by
    change (H.vertices ×ˢ (univ : Finset (Sheet r p))).card = _
    rw [card_product,card_univ]
  rw [dim,Nat.cast_mul] at bound
  have sumLE := (show (∑ l, ((missed l).card : ℝ)) ≤ ((K.vertices \ K.covered M).card : ℝ) by exact_mod_cast count).trans bound
  have sheet : ∃ l : Sheet r p, ((missed l).card : ℝ) ≤ ξ*H.vertices.card := by
    by_contra! bad
    have ne : (univ : Finset (Sheet r p)).Nonempty :=
      ⟨(⟨0,by omega⟩,0),mem_univ _⟩
    have lt := sum_lt_sum_of_nonempty ne (fun l _ => bad l)
    simp only [sum_const,card_univ,nsmul_eq_mul] at lt
    linarith
  obtain ⟨l,hl⟩ := sheet
  exact ⟨onSheet H M l,onSheet_matching H hM l,hl⟩

end
end DistinctCycleLengths.HypergraphMatching
