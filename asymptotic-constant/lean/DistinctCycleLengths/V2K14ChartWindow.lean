module
public import DistinctCycleLengths.V2K14WindowSupport
public import DistinctCycleLengths.V2K14SpecialGirth

/-! Support certificates for spherical, tilted, product and simplex charts.
The bounds are on the joint random metric, before taking cycle marginals. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Window
open V2K14Fixed V2Completion Finset Set MeasureTheory MetricFamily
open scoped ENNReal
noncomputable section

abbrev WindowRows (r : AffineRow) (μ : Measure (Fin r.edges → ℝ)) :=
  (∑ C ∈ Mesh.cycles r.graph, μ.map (lengthOn C)) (Icc 0 maxLength)ᶜ = 0

private theorem capped (r : AffineRow) (μ : Measure (Fin r.edges → ℝ)) (f : ℕ × ℕ → ℕ)
    (ok : endpointOK r f = true) (den : 0 < r.edgeDen)
    (bounds : ∀ᵐ x ∂μ, ∀ e, 0 ≤ x e ∧ x e ≤ AffineRow.scale*(f r.weights[e.val]:ℝ)/r.edgeDen) :
    WindowRows r μ := by
  unfold WindowRows
  rw [Measure.finsetSum_apply]
  apply sum_eq_zero
  intro C hc
  have bound := (endpoint_mem r f ok den C hc).2
  apply ae_iff.mp
  apply (ae_map_iff (measurable_lengthOn C).aemeasurable measurableSet_Icc).mpr
  filter_upwards [bounds] with x hx
  exact ⟨sum_nonneg (fun e _ => (hx e).1),(sum_le_sum (fun e _ => (hx e).2)).trans bound⟩

def sphereCap (w : ℕ × ℕ) := w.1 + (w.1+1)/2

def sphereCheck (r : SphereRow) : Bool := endpointOK r.base sphereCap && decide
  (∀ e : Fin r.base.edges, (∑ j : Fin r.dim, (r.entry e.val j.val)^2) ≤
    ((((r.base.weights[e.val].1+1)/2:ℕ):ℤ)^2))

private theorem chart_push {X : Type} [MeasurableSpace X] {m : ℕ} (P : Measure X)
    (F : X → Fin m → ℝ) (fm : Measurable F) (b : Fin m → ℝ)
    (h : ∀ᵐ x ∂P, ∀ e, 0 ≤ F x e ∧ F x e ≤ b e) :
    ∀ᵐ x ∂P.map F, ∀ e, 0 ≤ x e ∧ x e ≤ b e := by
  apply (ae_map_iff fm.aemeasurable ?_).mpr h
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => (measurableSet_le measurable_const (measurable_pi_apply e)).inter
    (measurableSet_le (measurable_pi_apply e) measurable_const)

theorem sphere_row (r : SphereRow) (ok : r.valid = true) (checked : sphereCheck r = true)
    (ν : Measure (Sphere.E r.dim)) :
    WindowRows r.base (ENNReal.ofReal r.base.weight • ν.map r.metric) := by
  simp only [sphereCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  have hv := ok
  simp only [SphereRow.valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  apply capped r.base _ sphereCap checked.1 hv.1.1.2.1
  apply Measure.ae_smul_measure
  apply chart_push _ _ r.measurable_metric
  refine Filter.Eventually.of_forall fun x e => ⟨(r.physical ok x e).le,?_⟩
  let b := (r.base.weights[e.val].1+1)/2
  have sq : ‖r.vector e‖^2 ≤ (b:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin r.dim, (r.entry e.val j.val:ℝ)^2) ≤ (b:ℝ)^2
    exact_mod_cast checked.2 e
  have n : ‖r.vector e‖ ≤ (b:ℝ) := by nlinarith only [sq,Nat.cast_nonneg (α:=ℝ) b]
  have hp := Sphere.projection_bound (r.vector e) x
  rw [Real.norm_eq_abs] at hp
  have der := (le_abs_self (Sphere.projection (r.vector e) x)).trans (hp.trans n)
  change r.factor*(r.center e+_) ≤ _
  rw [show AffineRow.scale*(sphereCap r.base.weights[e.val]:ℝ)/r.base.edgeDen =
    r.factor*(r.center e+(b:ℝ)) by unfold SphereRow.factor SphereRow.center sphereCap; push_cast; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add_right der _) (div_nonneg (by norm_num [AffineRow.scale]) (Nat.cast_nonneg _))

def twiceCenter (w : ℕ × ℕ) := 2*w.1

theorem product_row (r : ProductRow) (ok : r.valid = true)
    (checked : endpointOK r.base twiceCenter = true) : WindowRows r.base r.law := by
  have hv := ok
  simp only [ProductRow.valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  apply capped r.base _ twiceCenter checked hv.1.1.2.1
  apply Measure.ae_smul_measure
  apply chart_push _ _ r.measurable_metric
  refine Filter.Eventually.of_forall fun x e => ⟨(r.physical ok x e).le,?_⟩
  have off := (le_abs_self _).trans ((r.safe ok e).2 x).le
  change r.factor*(r.center e + _) ≤ _
  rw [show AffineRow.scale*(twiceCenter r.base.weights[e.val]:ℝ)/r.base.edgeDen =
    r.factor*(r.center e + r.center e) by unfold ProductRow.factor ProductRow.center twiceCenter; push_cast; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add_right off _) (div_nonneg (by norm_num [AffineRow.scale]) (Nat.cast_nonneg _))

def simplexCheck (r : SimplexRow) : Bool := endpointOK r.base twiceCenter && decide
  (∀ (e : Fin r.base.edges) (j : Fin (r.dim+1)),
    (r.dim+1)*r.entry e.val j.val ≤ 2*r.base.weights[e.val].1)

theorem simplex_row (r : SimplexRow) (ok : r.valid = true) (checked : simplexCheck r = true) :
    WindowRows r.base r.law := by
  simp only [simplexCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  have hv := ok
  simp only [SimplexRow.valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  apply capped r.base _ twiceCenter checked.1 hv.1.1.2.1
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.mpr
  intro j _
  apply chart_push _ _ (r.measurable_metric j)
  filter_upwards [Simplex.ae_interior r.dim] with x hx e
  let z := fun i : Fin (r.dim+1) => (r.entry e.val i.val:ℝ)
  have fp : 0 ≤ AffineRow.scale/(r.base.edgeDen:ℝ) := div_nonneg (by norm_num [AffineRow.scale]) (Nat.cast_nonneg _)
  have term (a : Fin (r.dim+1)) :
      Simplex.bary x a*(((r.dim:ℝ)+1)*z (a+j)) ≤ Simplex.bary x a*(2*(r.base.weights[e.val].1:ℝ)) :=
    mul_le_mul_of_nonneg_left (by dsimp [z];exact_mod_cast checked.2 e (a+j)) (Simplex.bary_pos hx _).le
  have total := sum_le_sum (s:=univ) (fun a _ => term a)
  simp only [←sum_mul,Simplex.bary_sum,one_mul] at total
  have bound : ((r.dim:ℝ)+1)*Simplex.chart z j x ≤ 2*(r.base.weights[e.val].1:ℝ) := by
    unfold Simplex.chart
    rw [mul_sum]
    exact (sum_congr rfl (fun a _ => by ring)).trans_le total
  have p := Simplex.chart_pos (fun i => Nat.cast_pos.mpr ((r.fields ok e).2.2 i)) j hx
  change 0 ≤ r.factor*Simplex.chart z j x ∧ _ ≤ _
  constructor
  · exact mul_nonneg (div_nonneg (by unfold AffineRow.scale; positivity) (Nat.cast_nonneg _)) p.le
  · have rhs := mul_le_mul_of_nonneg_left bound fp
    unfold SimplexRow.metric SimplexRow.factor twiceCenter
    push_cast
    dsimp only [z] at rhs
    convert rhs using 1 <;> ring

end
end DistinctCycleLengths.V2K14.Window
