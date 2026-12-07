module
public import DistinctCycleLengths.V2MaskElimination
public import DistinctCycleLengths.V2MaskCertificate

/-! A second, polynomial-time test per cycle-space word. Before eliminating
absent coordinates it discards each generator whose chord is absent. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph.Spectrum
open V2XorCatalogue

def gaussian (a : Spectrum) (w : ℕ) : Bool :=
  let chosen := a.generators.filter fun p => w.testBit p.1.val
  Elimination.test a.shape.endpoints.length (chosen.map Prod.snd) w

theorem gaussian_test (a : Spectrum) (bounds : ∀ p ∈ a.generators, p.2 < 2^a.shape.endpoints.length)
    (w : ℕ) : a.gaussian w = scopedTest a.generators w := by
  let chosen := a.generators.filter fun p => w.testBit p.1.val
  apply Elimination.test_eq chosen
  exact span_bound _ (fun p hp => bounds p (List.mem_filter.mp hp).1)

theorem gaussian_words (a : Spectrum) (top : a.topologyOK)
    (eq : a.masks = (span a.generators).filter a.gaussian) : a.wordsOK := by
  simp only [topologyOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at top
  apply beq_iff_eq.mpr
  rw [eq]
  exact List.filter_congr (fun w _ => gaussian_test a (fun p hp => (top.1.2 p hp).2) w)

end DistinctCycleLengths.V2MaskGraph.Spectrum
