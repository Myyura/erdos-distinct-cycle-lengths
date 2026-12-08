module
public import DistinctCycleLengths.ExhaustionStep

/-! The inductive exhaustion statement with explicit infinite sets of
bad indices and source indices. The next saved family contains the
previous saved family at its paired source index, and admits the
packet bound on this same subsequence. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Filter MeasureTheory Mesh Mesh.Cutoff
open scoped Classical Topology
noncomputable section
variable {R M γ : ℝ} {m : ℕ}
def Invariant.subsequence (s : Invariant R M γ m) (φ : ℕ→ℕ) (mono : StrictMono φ) :
    Invariant R M γ m where
  saved := s.saved ∘ φ
  remainder := s.remainder ∘ φ
  tight := s.tight.comp mono.tendsto_atTop
  blocks j := s.blocks (φ j)
  cap j := s.cap (φ j)
  rank j := s.rank (φ j)
  cost j := s.cost (φ j)
  near _ h := mono.tendsto_atTop.eventually (s.near _ h)
  residual _ h := mono.tendsto_atTop.eventually (s.residual _ h)

theorem paired_exhaustion_step {C δ c B a A₂ : ℝ} (s : Invariant R M γ m)
    (cn : 0≤C) (cuts : WholeBalancedCuts C) (structureLemma : Structure46)
    (ap : 0<a) (dp : 0<δ) (scale : ∀ᶠ k : ℕ in atTop,Secondary C δ a γ k)
    (pack : PackingAt R M A₂ δ c B) (bad source : ℕ→ℕ) (strict : StrictMono bad) (sources : StrictMono source)
    (fail : ∀ i,¬RateMesh (bad i) (firstAllowance C M+A₂+6) δ c B) :
    ∃ t : Invariant R M γ (m+1), ∃ i j : ℕ→ℕ,
      StrictMono (bad ∘ i) ∧ StrictMono (source ∘ j) ∧
      Set.range (bad ∘ i) ⊆ Set.range bad ∧ Set.range (source ∘ j) ⊆ Set.range source ∧
      (∀ ℓ,¬RateMesh (bad (i ℓ)) (firstAllowance C M+A₂+6) δ c B) ∧
      (∃ added : ℕ→Decorated,∀ ℓ,t.saved ℓ=(s.saved (j ℓ)).join (added ℓ)) ∧
      ∀ᶠ k : ℕ in atTop,∀ᶠ ℓ : ℕ in atTop,
        ∃ H : Family,H.Ready k δ c B ∧ H.cycles≤(t.saved ℓ).carrier.cycles ∧
          (t.saved ℓ).carrier.profit-(A₂+1)/k≤H.profit := by
  obtain ⟨next,i,j,im,jm,fail',add,eq⟩ := exhaustion_step_sources s cn cuts structureLemma ap dp scale pack bad strict fail
  have bd (a) : (next.saved a).carrier.cycles≤volume ∧ (next.saved a).carrier.rank≤R ∧ (next.saved a).carrier.cost≤M := by
    refine ⟨(Measure.le_add_right le_rfl).trans (next.cap a),?_,?_⟩
    · linarith only [next.rank a,(next.remainder a).rank_nonneg]
    · linarith only [next.cost a,(next.remainder a).cost_nonneg]
  obtain ⟨f,fm,havePack⟩ := pack next.saved next.tight bd
  exact ⟨next.subsequence f fm,i∘f,j∘f,(strict.comp im).comp fm,(sources.comp jm).comp fm,
    fun _ ⟨z,h⟩ => ⟨i (f z),h⟩,fun _ ⟨z,h⟩ => ⟨j (f z),h⟩,fun z => fail' (f z),⟨add∘f,fun z => eq (f z)⟩,havePack⟩

end
end DistinctCycleLengths.Exhaustion
