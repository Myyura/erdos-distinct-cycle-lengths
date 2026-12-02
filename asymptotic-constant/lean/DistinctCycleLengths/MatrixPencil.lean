module
public import Mathlib.Analysis.Matrix.Order

/-! Spectral factorization of the determinant pencil used in Lemma 5.2. -/
public section
namespace DistinctCycleLengths.SpanningTree

open Matrix Unitary
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
private abbrev Mat (n : Type*) := Matrix n n ℝ

private theorem normalized_pencil (D : Mat n) (hD : D.PosSemidef) (h1 : (1-D).PosSemidef) :
    ∃ eigen : n → ℝ, (∀ i, 0 ≤ eigen i ∧ eigen i ≤ 1) ∧
      ∀ w : ℝ, (1 + w • D).det = ∏ i, (1 + w * eigen i) := by
  let V := hD.isHermitian.eigenvectorUnitary
  let d := hD.isHermitian.eigenvalues
  let φ := conjStarAlgAut ℝ (Mat n) (star V)
  have hdg : φ D = diagonal d := by
    simpa [φ,V,d,Function.comp_def] using hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have sem : (φ (1-D)).PosSemidef := by
    exact h1.conjTranspose_mul_mul_same (V : Mat n)
  rw [map_sub,map_one,hdg] at sem
  refine ⟨d, fun i => ⟨hD.eigenvalues_nonneg i, ?_⟩, ?_⟩
  · have h := sem.diag_nonneg (i := i)
    simpa [sub_nonneg] using h
  intro w
  have detφ (X : Mat n) : (φ X).det = X.det := by
    change (star (V : Mat n) * X * (V : Mat n)).det = X.det
    have hinv := congrArg Matrix.det (Unitary.coe_star_mul_self V)
    simp only [det_mul,det_one] at hinv
    simp only [det_mul]
    linear_combination X.det * hinv
  rw [← detφ, map_add, map_one, map_smul,hdg]
  have diag : 1 + w • diagonal d = diagonal (fun i => 1 + w*d i) := by
    ext i j
    by_cases eq : i=j <;> simp [diagonal,eq]
  rw [diag,det_diagonal]

theorem determinantPencil (A B : Matrix n n ℝ)
    (hA : A.PosDef) (hB : B.PosSemidef) (hAB : (A-B).PosSemidef) :
    ∃ eigen : n → ℝ, (∀ i, 0 ≤ eigen i ∧ eigen i ≤ 1) ∧ ∀ w : ℝ,
      (A + w • B).det = A.det * ∏ i, (1 + w * eigen i) := by
  obtain ⟨X, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hX : IsUnit X := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hz
    have ha := hA.det_pos
    rw [hx,det_mul,hz,mul_zero] at ha
    exact (lt_irrefl _ ha)
  lift X to (Mat n)ˣ using hX
  let Y : Mat n := ↑X⁻¹
  have hXY : (X : Mat n) * Y = 1 := X.mul_inv
  have hYX : Y * (X : Mat n) = 1 := X.inv_mul
  have normA : star Y * A * Y = 1 := by
    rw [hx,← mul_assoc,← star_mul,mul_assoc,hXY,mul_one,star_one]
  let D := star Y * B * Y
  have hD : D.PosSemidef := hB.conjTranspose_mul_mul_same Y
  have diff := hAB.conjTranspose_mul_mul_same Y
  change (star Y * (A-B) * Y).PosSemidef at diff
  rw [mul_sub,sub_mul,normA] at diff
  obtain ⟨eigen,hbounds,he⟩ := normalized_pencil D hD diff
  refine ⟨eigen,hbounds,fun w => ?_⟩
  have hB' : star (X : Mat n) * D * (X : Mat n) = B := by
    dsimp [D]
    rw [← mul_assoc,← mul_assoc,← star_mul,hYX,star_one,one_mul,mul_assoc,hYX,mul_one]
  have fac : star (X : Mat n) * (1+w•D) * (X : Mat n) = A+w•B := by
    rw [mul_add,add_mul,mul_one,← hx,Matrix.mul_smul,Matrix.smul_mul,hB']
  rw [← fac,det_mul,det_mul,he, hx,det_mul]
  ring

end DistinctCycleLengths.SpanningTree
