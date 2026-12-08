module
public import DistinctCycleLengths.PaperCoverageExhaustion
public import DistinctCycleLengths.PaperRateTheorem

/-! Lemma 4.10 on the paired bad-order and source subsequences. The
packet constant is uniform in the mesh tests and the rank decrement
is uniform in the exhaustion stage. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter Exhaustion Mesh Mesh.Cutoff

theorem lemma_4_10 (R M : ℝ) (rp : 0<R) (mp : 0<M) :
    ∃ A₂ : ℝ,0≤A₂ ∧ ∀ δ c B : ℝ,0<δ → 0<c → 0<B →
      ∃ γ : ℝ,0<γ ∧ ∀ (m : ℕ) (s : Invariant R M γ m) (bad source : ℕ→ℕ),
        StrictMono bad → StrictMono source →
        (∀ i,¬RateMesh (bad i) (firstAllowance 256000 M+A₂+6) δ c B) →
        ∃ t : Invariant R M γ (m+1), ∃ i j : ℕ→ℕ,
          StrictMono (bad ∘ i) ∧ StrictMono (source ∘ j) ∧
          Set.range (bad ∘ i) ⊆ Set.range bad ∧ Set.range (source ∘ j) ⊆ Set.range source ∧
          (∀ ℓ,¬RateMesh (bad (i ℓ)) (firstAllowance 256000 M+A₂+6) δ c B) ∧
          (∃ added : ℕ→Decorated,∀ ℓ,t.saved ℓ=(s.saved (j ℓ)).join (added ℓ)) ∧
          ∀ᶠ k : ℕ in atTop,∀ᶠ ℓ : ℕ in atTop,
            ∃ H : Family,H.Ready k δ c B ∧ H.cycles≤(t.saved ℓ).carrier.cycles ∧
              (t.saved ℓ).carrier.profit-(A₂+1)/k≤H.profit := by
  obtain ⟨A₂,ap,supply⟩ := lemma_4_9 R M rp mp
  refine ⟨A₂,ap,?_⟩
  intro δ c B dp cp bp
  obtain ⟨γ,a,gp,pos,sc⟩ := second_scale (C:=24*256000+58) (by norm_num) dp
  exact ⟨γ,gp,fun _ s bad source im jm fail =>
    paired_exhaustion_step s (by norm_num) lemma_4_3 structural_extraction pos dp sc (supply δ c B dp cp bp) bad source im jm fail⟩

end DistinctCycleLengths
