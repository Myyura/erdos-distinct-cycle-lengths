module
public import DistinctCycleLengths.V2K14Sphere

/-! The independent coordinates of a uniform box, and the six coordinate
projections of two independent isotropic directions in three dimensions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open MeasureTheory Finset Set
open scoped ENNReal RealInnerProductSpace
noncomputable section

structure Noise (d : ℕ) where
  State : Type
  [measurableSpace : MeasurableSpace State]
  μ : Measure State
  [prob : IsProbabilityMeasure μ]
  signal : Fin d → State → ℝ
  measurable : ∀ j, Measurable (signal j)
  bounded : ∀ j x, |signal j x| ≤ 1
  mean : ∀ j, (∫ x, signal j x ∂μ) = 0

attribute [instance] Noise.measurableSpace Noise.prob

theorem Noise.integrable {d} (p : Noise d) (i) : Integrable (p.signal i) p.μ :=
  Integrable.mono' (integrable_const (1:ℝ)) (p.measurable i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => p.bounded i x)

instance : IsProbabilityMeasure V2Affine.unitLaw := by
  constructor
  simp [V2Affine.unitLaw,Real.volume_Ioo]

def coin (t : ℝ) : ℝ := 2*min 1 (max 0 t)-1

theorem coin_centered : (∫ t, coin t ∂V2Affine.unitLaw) = 0 := by
  have eq : coin =ᵐ[V2Affine.unitLaw] fun t => 2*t-1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx
    simp [coin,max_eq_right hx.1.le,min_eq_right hx.2.le]
  rw [integral_congr_ae eq,V2Affine.unitLaw,restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_sub (f := fun t : ℝ => 2*t) (g := fun _ : ℝ => 1) ((continuous_const.mul continuous_id).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const]
  norm_num

def cubeSignal (i : Fin 3) (x : ℝ × ℝ × ℝ) := ![coin x.1,coin x.2.1,coin x.2.2] i

def cubeNoise : Noise 3 where
  State := ℝ × ℝ × ℝ
  μ := V2Affine.unitLaw.prod (V2Affine.unitLaw.prod V2Affine.unitLaw)
  signal := cubeSignal
  measurable i := by
    have h : Measurable coin := by unfold coin; fun_prop
    fin_cases i
    · exact h.comp measurable_fst
    · exact h.comp (measurable_fst.comp measurable_snd)
    · exact h.comp (measurable_snd.comp measurable_snd)
  bounded i x := by
    have bound (t : ℝ) : |coin t| ≤ 1 := by
      have h : 0 ≤ min 1 (max 0 t) := le_min (by norm_num) (le_max_left ..)
      have k := min_le_left 1 (max 0 t)
      exact abs_le.mpr ⟨by unfold coin; linarith,by unfold coin; linarith⟩
    fin_cases i <;> simpa [cubeSignal] using (bound _)
  mean i := by
    fin_cases i
    · change (∫ x : ℝ × ℝ × ℝ, coin x.1 ∂_) = _
      rw [integral_fun_fst,coin_centered,smul_zero]
    · change (∫ x : ℝ × ℝ × ℝ, (fun y : ℝ × ℝ => coin y.1) x.2 ∂_) = _
      rw [integral_fun_snd (fun y : ℝ × ℝ => coin y.1),integral_fun_fst,coin_centered,smul_zero,smul_zero]
    · change (∫ x : ℝ × ℝ × ℝ, (fun y : ℝ × ℝ => coin y.2) x.2 ∂_) = _
      rw [integral_fun_snd (fun y : ℝ × ℝ => coin y.2),integral_fun_snd,coin_centered,smul_zero,smul_zero]

def sphereAxis (i : Fin 3) : Sphere.E 3 := EuclideanSpace.single i 1

theorem sphereAxis_norm (i : Fin 3) : ‖sphereAxis i‖ = 1 := by simp [sphereAxis]

def pairSignal (j : Fin 6) (x : Sphere.E 3 × Sphere.E 3) :=
  if h : j.val < 3 then Sphere.projection (sphereAxis ⟨j.val,h⟩) x.1
  else Sphere.projection (sphereAxis ⟨j.val-3,by omega⟩) x.2

def spherePairNoise : Noise 6 where
  State := Sphere.E 3 × Sphere.E 3
  μ := (Sphere.reference 3).prod (Sphere.reference 3)
  signal := pairSignal
  measurable j := by
    unfold pairSignal
    split
    · exact (Sphere.measurable_projection _).comp measurable_fst
    · exact (Sphere.measurable_projection _).comp measurable_snd
  bounded j x := by
    unfold pairSignal
    split
    · simpa only [Real.norm_eq_abs,sphereAxis_norm] using Sphere.projection_bound (sphereAxis _) x.1
    · simpa only [Real.norm_eq_abs,sphereAxis_norm] using Sphere.projection_bound (sphereAxis _) x.2
  mean j := by
    unfold pairSignal
    split
    · rw [integral_fun_fst,Sphere.integral_projection,smul_zero]
    · rw [integral_fun_snd,Sphere.integral_projection,smul_zero]

inductive ProductChart where
  | cube | spherePair

def ProductChart.dim : ProductChart → ℕ | .cube => 3 | .spherePair => 6
def ProductChart.noise : (c : ProductChart) → Noise c.dim
  | .cube => cubeNoise
  | .spherePair => spherePairNoise

end
end DistinctCycleLengths.V2K14Fixed
