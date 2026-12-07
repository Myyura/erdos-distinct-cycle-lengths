module
public import DistinctCycleLengths.V2MaskCertificate

/-! Exact integer endpoints of the pushforwards for a checked affine
graph. Both endpoints are computed on the same labelled edge set. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph
open Finset Mesh MeasureTheory MetricFamily V2K14Fixed V2XorCatalogue
open scoped Classical ENNReal

def endpoints (r : AffineRow) (w : ℕ) : ℕ × ℕ :=
  (∑ e ∈ decode r.edges w, r.weights[e.val].1, ∑ e ∈ decode r.edges w, r.weights[e.val].2)

noncomputable section

def integerBand (r : AffineRow) (ab : ℕ × ℕ) : Measure ℝ :=
  let left := AffineRow.scale*ab.1/r.edgeDen
  let right := AffineRow.scale*ab.2/r.edgeDen
  if ab.1 = ab.2 then ENNReal.ofReal r.weight • Measure.dirac left
  else V2Affine.intervalLaw r.weight left right

private theorem endpoint_sum (r : AffineRow) (w : ℕ) (pr : ℕ × ℕ → ℕ) :
    (∑ e ∈ decode r.edges w, AffineRow.scale*(pr r.weights[e.val]:ℝ)/r.edgeDen) =
      AffineRow.scale*(∑ e ∈ decode r.edges w, pr r.weights[e.val]:ℕ)/r.edgeDen := by
  push_cast
  rw [mul_sum,sum_div]

theorem band_integer (r : AffineRow) (ok : r.valid) (w : ℕ) :
    r.band (decode r.edges w) = integerBand r (endpoints r w) := by
  have den : 0 < r.edgeDen := by
    simp only [AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.2.1
  let ends := endpoints r w
  have left : lengthOn (decode r.edges w) r.start = AffineRow.scale*ends.1/r.edgeDen :=
    endpoint_sum r w Prod.fst
  have right : lengthOn (decode r.edges w) r.finish = AffineRow.scale*ends.2/r.edgeDen :=
    endpoint_sum r w Prod.snd
  have equal : AffineRow.scale*ends.1/(r.edgeDen:ℝ) = AffineRow.scale*ends.2/(r.edgeDen:ℝ) ↔ ends.1 = ends.2 := by
    have hr : (r.edgeDen:ℝ) ≠ 0 := by exact_mod_cast den.ne'
    have hs : AffineRow.scale ≠ 0 := by norm_num [AffineRow.scale]
    simp [div_eq_mul_inv,hr,hs]
  dsimp only [AffineRow.band, integerBand]
  simp only [left,right,equal]
  rfl

theorem integer_marginals {r : AffineRow} {a : Spectrum.Verified} (ok : r.valid)
    (same : Spectrum.aligned r a) :
    ∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C) =
      ((a.data.masks.map (endpoints r)).map (integerBand r)).sum := by
  rw [Spectrum.checked_band_sum same,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun w _ => band_integer r ok w

end
end DistinctCycleLengths.V2MaskGraph
