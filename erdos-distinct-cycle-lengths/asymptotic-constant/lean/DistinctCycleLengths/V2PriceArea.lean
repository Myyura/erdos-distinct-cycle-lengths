module
public import DistinctCycleLengths.V2EnvelopeHull
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Pointwise upper enclosures for the exponential and a finite hull.
An affine chord covers a convex function between certified endpoints;
a tangent below the exponential identifies intervals paid by the
exponential alone. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Set Real MeasureTheory
open scoped Topology Classical
noncomputable section

def centre : ℝ := alpha*(8/3-kappa)
def exponential (t : ℝ) := temperature*exp ((centre-t)/temperature-1)

def hullPrice : List QPoint → ℝ → ℝ
  | [], t => exponential t
  | p::ps,t => max (atLength p t) (hullPrice ps t)

theorem hull_continuous (lines : List QPoint) : Continuous (hullPrice lines) := by
  induction lines with
  | nil => change Continuous exponential; unfold exponential; fun_prop
  | cons p ps ih => exact (show Continuous (atLength p) by unfold atLength; fun_prop).max ih

theorem exp_pos' (t : ℝ) : 0 < exponential t := mul_pos temperature_pos (exp_pos _)

theorem exponential_tangent (x z : ℝ) :
    exponential z - exponential z/temperature*(x-z) ≤ exponential x := by
  have he : exponential x = exponential z*exp (-(x-z)/temperature) := by
    unfold exponential
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x-z)/temperature)) (exp_pos' z).le
  convert h using 1
  ring

private theorem exp_chord {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u+v=1) (a b : ℝ) :
    exponential (u*a+v*b) ≤ u*exponential a+v*exponential b := by
  let a' := (centre-a)/temperature-1
  let b' := (centre-b)/temperature-1
  have h := convexOn_exp.2 (Set.mem_univ a') (Set.mem_univ b') hu hv sum
  simp only [smul_eq_mul] at h
  have eq : (centre-(u*a+v*b))/temperature-1 = u*a'+v*b' := by
    dsimp [a',b']
    calc
      _ = ((u+v)*centre-(u*a+v*b))/temperature-(u+v) := by rw [sum]; ring
      _ = _ := by ring
  unfold exponential
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left h temperature_pos.le]

theorem hull_chord (lines : List QPoint) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (sum : u+v=1) (a b : ℝ) :
    hullPrice lines (u*a+v*b) ≤ u*hullPrice lines a+v*hullPrice lines b := by
  induction lines with
  | nil => exact exp_chord hu hv sum a b
  | cons p ps ih =>
    simp only [hullPrice]
    apply max_le
    · have eq : atLength p (u*a+v*b) = u*atLength p a+v*atLength p b := by
        unfold atLength
        calc
          _ = (u+v)*↑p.2-(↑p.1:ℝ)*(u*a+v*b) := by rw [sum,one_mul]
          _ = _ := by ring
      rw [eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hu)
        (mul_le_mul_of_nonneg_left (le_max_left ..) hv)
    · exact ih.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hu)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hv))

theorem exponential_integral (a b : ℝ) :
    (∫ t in a..b, exponential t) = temperature*(exponential a-exponential b) := by
  have nz := temperature_pos.ne'
  have der (x : ℝ) : HasDerivAt (fun t => -temperature*exponential t) (exponential x) x := by
    unfold exponential
    convert (((((hasDerivAt_id x).const_sub centre).div_const temperature).sub_const 1).exp.const_mul
      temperature).const_mul (-temperature) using 1
    · simp only [id_eq]
    · simp only [id_eq]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    ((show Continuous exponential by unfold exponential; fun_prop).intervalIntegrable ..)]
  ring

/-- Integrating the endpoint chord is exact for lines, and is a
trapezoidal upper estimate for the entire convex hull. -/
theorem chord_integral (lines : List QPoint) {a b A B : ℝ} (ab : a < b)
    (ha : hullPrice lines a ≤ A) (hb : hullPrice lines b ≤ B) :
    (∫ t in a..b, hullPrice lines t) ≤ (b-a)*(A+B)/2 := by
  let chord (x : ℝ) := (b-x)/(b-a)*A+(x-a)/(b-a)*B
  have minor : ∀ x ∈ Icc a b, hullPrice lines x ≤ chord x := by
    intro x hx
    have hu := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ab.le)
    have hv := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ab.le)
    have sum : (b-x)/(b-a)+(x-a)/(b-a)=1 := by field_simp [sub_ne_zero.mpr ab.ne']; ring
    have eq : (b-x)/(b-a)*a+(x-a)/(b-a)*b=x := by field_simp [sub_ne_zero.mpr ab.ne']; ring
    have bound := hull_chord lines hu hv sum a b
    rw [eq] at bound
    exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv))
  let F (x : ℝ) := ((b*x-x^2/2)*A+(x^2/2-a*x)*B)/(b-a)
  have der (x : ℝ) : HasDerivAt F (chord x) x := by
    have h := hasDerivAt_id x
    have d₁ := ((h.const_mul b).sub ((h.pow 2).div_const 2)).mul_const A
    have d₂ := (((h.pow 2).div_const 2).sub (h.const_mul a)).mul_const B
    convert (d₁.add d₂).div_const (b-a) using 1
    all_goals dsimp [chord,F,id] <;> ring
  calc
    _ ≤ ∫ t in a..b, chord t := intervalIntegral.integral_mono_on ab.le
      ((hull_continuous lines).intervalIntegrable ..) ((show Continuous chord by dsimp [chord]; fun_prop).intervalIntegrable ..) minor
    _ = F b-F a := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      ((show Continuous chord by dsimp [chord]; fun_prop).intervalIntegrable ..)
    _ = _ := by dsimp [F]; field_simp [sub_ne_zero.mpr ab.ne']; ring

end
end DistinctCycleLengths.V2.TwoState
