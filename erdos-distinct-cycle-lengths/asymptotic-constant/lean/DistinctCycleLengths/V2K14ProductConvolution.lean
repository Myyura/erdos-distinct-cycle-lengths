module
public import DistinctCycleLengths.V2K14ProductRow
public import DistinctCycleLengths.V2K14SphereDensity
public import Mathlib.MeasureTheory.Group.Convolution

/-! Cycle-length marginals of product laws. Each factor retains all edge
correlations within the physical cycle. The convolution uses independence
only between the respective factors of the product law. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.ProductRow
open Finset Set MeasureTheory MetricFamily
open scoped ENNReal RealInnerProductSpace
noncomputable section

theorem sum_of_independent {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → ℝ) (g : Y → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (fun p => f p.1 + g p.2) = (μ.map f).conv (ν.map g) := by
  rw [Measure.conv, Measure.map_prod_map μ ν hf hg, Measure.map_map (g := fun x : ℝ × ℝ => x.1+x.2) (measurable_fst.add measurable_snd) (hf.prodMap hg)]
  rfl

def band (a : ℝ) : Measure ℝ := (Sphere.densityLaw Sphere.densityThree).map (fun t => a*t)

theorem coin_uniform : V2Affine.unitLaw.map coin = Sphere.densityLaw Sphere.densityThree := by
  have eq : coin =ᵐ[V2Affine.unitLaw] V2Affine.affine (-1) 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx
    simp only [coin, V2Affine.affine,max_eq_right hx.1.le,min_eq_right hx.2.le]
    ring
  rw [Measure.map_congr eq, V2Affine.uniform_affine (by norm_num : (-1:ℝ) ≠ 1)]
  norm_num [Sphere.densityLaw,Sphere.densityThree,withDensity_const]

theorem signed_coin (a : ℝ) : V2Affine.unitLaw.map (fun t => a*coin t) = band a := by
  rw [band, ← coin_uniform, Measure.map_map (g := fun t : ℝ => a*t) (measurable_const.mul measurable_id) (by unfold coin; fun_prop)]
  rfl

theorem cube_sum (a b c : ℝ) :
    cubeNoise.μ.map (fun x => a*coin x.1 + (b*coin x.2.1 + c*coin x.2.2)) =
      (band a).conv ((band b).conv (band c)) := by
  have m (q : ℝ) : Measurable (fun x => q*coin x) := by unfold coin; fun_prop
  change (V2Affine.unitLaw.prod (V2Affine.unitLaw.prod V2Affine.unitLaw)).map (fun x : ℝ × ℝ × ℝ => a*coin x.1+(b*coin x.2.1+c*coin x.2.2)) = _
  rw [sum_of_independent V2Affine.unitLaw (V2Affine.unitLaw.prod V2Affine.unitLaw) (fun t : ℝ => a*coin t) (fun t : ℝ × ℝ => b*coin t.1 + c*coin t.2) (m a)
    (((m b).comp measurable_fst).add ((m c).comp measurable_snd)),
    sum_of_independent V2Affine.unitLaw V2Affine.unitLaw (fun t => b*coin t) (fun t => c*coin t) (m b) (m c),
    signed_coin, signed_coin, signed_coin]

theorem pair_sum (u v : Sphere.E 3) :
    spherePairNoise.μ.map (fun x => Sphere.projection u x.1 + Sphere.projection v x.2) =
      (band ‖u‖).conv (band ‖v‖) := by
  change ((Sphere.reference 3).prod (Sphere.reference 3)).map (fun x : Sphere.E 3 × Sphere.E 3 => Sphere.projection u x.1 + Sphere.projection v x.2) = _
  rw [sum_of_independent _ _ _ _ (Sphere.measurable_projection u) (Sphere.measurable_projection v),
    Sphere.radial_law (d := 2) u, Sphere.radial_law (d := 2) v,Sphere.axis_density_three]
  rfl

def coordinate (r : ProductRow) (C : Finset (Fin r.base.edges)) (i : ℕ) : ℝ :=
  ∑ e ∈ C, (r.entry e.val i : ℝ)

def cycleCenter (r : ProductRow) (C : Finset (Fin r.base.edges)) : ℝ := ∑ e ∈ C, r.center e

theorem length_coordinates (r : ProductRow) (C : Finset (Fin r.base.edges)) (x : r.shape.noise.State) :
    lengthOn C (r.metric x) = r.factor * (cycleCenter r C +
      ∑ i : Fin r.shape.dim, coordinate r C i.val * r.shape.noise.signal i x) := by
  rw [length_metric]
  congr 2
  unfold offset coordinate
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

def translated (r : ProductRow) (C : Finset (Fin r.base.edges)) (ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal r.base.weight • ν.map (fun t => r.factor*(cycleCenter r C+t))

private theorem law_of_offset (r : ProductRow) (C : Finset (Fin r.base.edges))
    (v : r.shape.noise.State → ℝ) (meas : Measurable v)
    (eq : ∀ x, lengthOn C (r.metric x) = r.factor*(cycleCenter r C+v x)) :
    r.law.map (lengthOn C) = translated r C (r.shape.noise.μ.map v) := by
  rw [law,Measure.map_smul _ (measurable_lengthOn C).aemeasurable,translated,Measure.map_map (measurable_lengthOn C) r.measurable_metric,
    Measure.map_map (g := fun t : ℝ => r.factor*(cycleCenter r C+t)) (measurable_const.mul (measurable_const.add measurable_id)) meas]
  exact congrArg (fun f => ENNReal.ofReal r.base.weight • r.shape.noise.μ.map f) (funext eq)

theorem cube_marginal (base : AffineRow) (shifts : List (List ℤ)) (C : Finset (Fin base.edges)) :
    let r : ProductRow := ⟨base,.cube,shifts⟩
    r.law.map (lengthOn C) = translated r C ((band (coordinate r C 0)).conv
      ((band (coordinate r C 1)).conv (band (coordinate r C 2)))) := by
  intro r
  rw [← cube_sum]
  apply law_of_offset r C (fun (x : ℝ × ℝ × ℝ) => coordinate r C 0*coin x.1 + (coordinate r C 1*coin x.2.1+coordinate r C 2*coin x.2.2))
  · change Measurable (fun x : ℝ × ℝ × ℝ => _)
    unfold coin
    fun_prop
  · intro x
    apply (length_coordinates r C x).trans
    congr 2
    change (∑ i : Fin 3, coordinate r C i.val * ![coin x.1,coin x.2.1,coin x.2.2] i) = _
    rw [Fin.sum_univ_three]
    exact add_assoc _ _ _

def tripleVector (a b c : ℝ) : Sphere.E 3 :=
  a • sphereAxis 0 + (b • sphereAxis 1 + c • sphereAxis 2)

theorem triple_projection (a b c : ℝ) (x : Sphere.E 3) :
    Sphere.projection (tripleVector a b c) x = a*Sphere.projection (sphereAxis 0) x +
      (b*Sphere.projection (sphereAxis 1) x + c*Sphere.projection (sphereAxis 2) x) := by
  simp [Sphere.projection,tripleVector,inner_add_left,real_inner_smul_left]

def cycleVector (r : ProductRow) (C : Finset (Fin r.base.edges)) (k : ℕ) : Sphere.E 3 :=
  tripleVector (coordinate r C k) (coordinate r C (k+1)) (coordinate r C (k+2))

theorem pair_marginal (base : AffineRow) (shifts : List (List ℤ)) (C : Finset (Fin base.edges)) :
    let r : ProductRow := ⟨base,.spherePair,shifts⟩
    r.law.map (lengthOn C) = translated r C ((band ‖cycleVector r C 0‖).conv
      (band ‖cycleVector r C 3‖)) := by
  intro r
  rw [← pair_sum]
  apply law_of_offset r C (fun x : Sphere.E 3 × Sphere.E 3 =>
    Sphere.projection (cycleVector r C 0) x.1 + Sphere.projection (cycleVector r C 3) x.2)
  · exact ((Sphere.measurable_projection _).comp measurable_fst).add
      ((Sphere.measurable_projection _).comp measurable_snd)
  · intro x
    apply (length_coordinates r C x).trans
    congr 2
    change (∑ i : Fin 6, coordinate r C i.val * pairSignal i x) = _
    rw [Fin.sum_univ_six]
    simp only [cycleVector,triple_projection]
    change _ = coordinate r C 0 * Sphere.projection (sphereAxis 0) x.1 +
      (coordinate r C 1 * Sphere.projection (sphereAxis 1) x.1 +
      coordinate r C 2 * Sphere.projection (sphereAxis 2) x.1) +
      (coordinate r C 3 * Sphere.projection (sphereAxis 0) x.2 +
      (coordinate r C 4 * Sphere.projection (sphereAxis 1) x.2 +
      coordinate r C 5 * Sphere.projection (sphereAxis 2) x.2))
    change (((((coordinate r C 0*Sphere.projection (sphereAxis 0) x.1+
      coordinate r C 1*Sphere.projection (sphereAxis 1) x.1)+coordinate r C 2*Sphere.projection (sphereAxis 2) x.1)+
      coordinate r C 3*Sphere.projection (sphereAxis 0) x.2)+coordinate r C 4*Sphere.projection (sphereAxis 1) x.2)+
      coordinate r C 5*Sphere.projection (sphereAxis 2) x.2) = _
    ring

end
end DistinctCycleLengths.V2K14Fixed.ProductRow
