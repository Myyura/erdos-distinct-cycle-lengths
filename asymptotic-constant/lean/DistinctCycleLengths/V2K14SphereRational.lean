module
public import DistinctCycleLengths.V2K14SphereEnvelope
public import DistinctCycleLengths.V2K14FixedSphereSpectrum

/-! The radial brackets in the fixed ledger are rational numbers in the
unscaled edge coordinates. Their validity can be checked by comparing
rational squares to a sum of squares of integer edge-vector sums. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow
open V2K14Fixed.Sphere MeasureTheory MetricFamily Finset Set
open scoped ENNReal

/-- Squared norm of the sum of the integer shift vectors on a physical cycle. -/
def shiftSquare (r : SphereRow) (C : Finset (Fin r.base.edges)) : ℤ :=
  ∑ j : Fin r.dim, (∑ e ∈ C, r.entry e.val j.val)^2

theorem shiftSquare_eq (r : SphereRow) (C : Finset (Fin r.base.edges)) :
    (r.shiftSquare C:ℝ) = ‖∑ e ∈ C, r.vector e‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold shiftSquare
  push_cast
  apply sum_congr rfl
  intro j _
  congr 1
  simp [SphereRow.vector]

/-- The center in the scaled length variable of the packing. -/
noncomputable def scaledCenter (r : SphereRow) (C : Finset (Fin r.base.edges)) :=
  r.factor*(∑ e ∈ C, r.center e)

/-- Turn interval or quadratic certificate entries into measures on
physical lengths. The mass already includes the scaling of the packing. -/
noncomputable def upperProfile (r : SphereRow) (C : Finset (Fin r.base.edges)) (L H : ℚ) : Measure ℝ :=
  let l := AffineRow.scale*(L:ℝ)
  let h := AffineRow.scale*(H:ℝ)
  let profile := if r.dim = 3 then outerThree (r.scaledCenter C) l h
                 else outerFive (r.scaledCenter C) l h
  ENNReal.ofReal r.base.weight • volume.withDensity (fun x => ENNReal.ofReal (profile x))

/-- Check a rational bracket using integer edge data. The two comparisons
are in the native length units used by the supplementary verifier. -/
theorem cycle_le_rational_profile (r : SphereRow) (C : Finset (Fin r.base.edges))
    (hd : r.dim=3 ∨ r.dim=5) (d : 0 < r.base.edgeDen) {L H : ℚ}
    (lp : 0 < L) (hp : 0 ≤ H)
    (low : ((r.base.edgeDen:ℚ)*L)^2 ≤ r.shiftSquare C)
    (high : (r.shiftSquare C:ℚ) ≤ ((r.base.edgeDen:ℚ)*H)^2) :
    r.law.map (lengthOn C) ≤ r.upperProfile C L H := by
  let ρ := ‖∑ e ∈ C, r.vector e‖
  have dp : 0 < (r.base.edgeDen:ℝ) := Nat.cast_pos.mpr d
  have lpos : 0 < (L:ℝ) := by exact_mod_cast lp
  have hpos : 0 ≤ (H:ℝ) := by exact_mod_cast hp
  have ls : ((r.base.edgeDen:ℝ)*(L:ℝ))^2 ≤ ρ^2 := by
    rw [show ρ^2 = (r.shiftSquare C:ℝ) from (r.shiftSquare_eq C).symm]
    exact_mod_cast low
  have hs : ρ^2 ≤ ((r.base.edgeDen:ℝ)*(H:ℝ))^2 := by
    rw [show ρ^2 = (r.shiftSquare C:ℝ) from (r.shiftSquare_eq C).symm]
    exact_mod_cast high
  have nr : 0 ≤ ρ := norm_nonneg _
  have lr : (L:ℝ) ≤ ρ/r.base.edgeDen := by
    apply (le_div_iff₀ dp).mpr
    nlinarith only [ls,nr,lpos,dp,mul_pos dp lpos]
  have rh : ρ/r.base.edgeDen ≤ (H:ℝ) := by
    apply (div_le_iff₀ dp).mpr
    nlinarith only [hs,nr,mul_nonneg dp.le hpos]
  have s : 0 < AffineRow.scale := by norm_num [AffineRow.scale]
  have scaled : r.factor*ρ = AffineRow.scale*(ρ/r.base.edgeDen) := by unfold factor; ring
  have lo : AffineRow.scale*(L:ℝ) ≤ r.factor*ρ := scaled ▸ mul_le_mul_of_nonneg_left lr s.le
  have hi : r.factor*ρ ≤ AffineRow.scale*(H:ℝ) := scaled ▸ mul_le_mul_of_nonneg_left rh s.le
  have image (q : ℝ → ℝ) : r.cycleImage C q =
      ENNReal.ofReal r.base.weight • affineImage (r.scaledCenter C) (r.factor*ρ) q := by
    unfold cycleImage affineImage scaledCenter
    congr 2 with z
    ring
  rcases hd with d3|d5
  · rw [r.cycle_density_three d3 C,image]
    unfold upperProfile
    simp only [d3,↓reduceIte]
    intro t
    exact mul_le_mul' le_rfl (bracket_three (a := r.scaledCenter C) (mul_pos s lpos) lo hi t)
  · rw [r.cycle_density_five d5 C,image]
    unfold upperProfile
    simp only [d5,show ¬5=3 by decide,↓reduceIte]
    intro t
    exact mul_le_mul' le_rfl (bracket_five (a := r.scaledCenter C) (mul_pos s lpos) lo hi t)

end DistinctCycleLengths.V2K14Fixed.SphereRow
