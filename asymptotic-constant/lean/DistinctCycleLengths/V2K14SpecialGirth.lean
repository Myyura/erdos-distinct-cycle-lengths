module
public import DistinctCycleLengths.V2K14GirthBounds
public import DistinctCycleLengths.V2K14FixedFamily

/-! Lower bounds for the physical metric under spherical, simplex and
product laws. The integer witness bounds every labelled cycle at once. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Girth
open V2K14Fixed MeasureTheory Mesh MetricFamily Set Finset
open scoped ENNReal Classical

structure FloorTable where
  numerators : List ℕ
  potentials : List (List ℕ)

def FloorTable.num (c : FloorTable) (e : ℕ) := (c.numerators[e]?).getD 0

def metricCheck (r : AffineRow) (c : FloorTable) : Bool :=
  decide ((0 < r.edgeDen ∧ 403*50000*r.edgeDen ≤ 300*33323*required r) ∧ ∀ e : Fin r.edges,
    required r ≤ c.num e + width (lookup c.potentials e (r.graph e).1) (lookup c.potentials e (r.graph e).2) ∧
    ∀ f : Fin r.edges, f < e →
      width (lookup c.potentials e (r.graph f).1) (lookup c.potentials e (r.graph f).2) ≤ c.num f)

noncomputable def edgeLower (r : AffineRow) (c : FloorTable) (e : Fin r.edges) :=
  AffineRow.scale/(r.edgeDen:ℝ)*c.num e

theorem use_metric_check {r : AffineRow} {c : FloorTable} (ok : metricCheck r c)
    (μ : Measure (Fin r.edges → ℝ)) (floor : ∀ᵐ x ∂μ, ∀ e, edgeLower r c e ≤ x e) :
    (∑ C ∈ Mesh.cycles r.graph, μ.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  obtain ⟨hc,h⟩ := of_decide_eq_true ok
  rw [Measure.finsetSum_apply]
  refine sum_eq_zero fun C hC => ?_
  have bound := cycle_lower r.graph (fun e => c.num e) (required r)
    (fun e v => lookup c.potentials e v) (fun e => (h e).1) (fun e => (h e).2) hC
  have den : 0 < (r.edgeDen:ℝ) := by exact_mod_cast hc.1
  have exactCap : (403:ℝ)*50000*r.edgeDen ≤ 300*33323*(required r:ℝ) := by exact_mod_cast hc.2
  have len : (required r:ℝ) ≤ ∑ e ∈ C, (c.num e:ℝ) := by exact_mod_cast bound
  have low : 4/3+1/100 ≤ ∑ e ∈ C, edgeLower r c e := by
    unfold edgeLower
    rw [←mul_sum,div_mul_eq_mul_div,le_div_iff₀ den]
    unfold AffineRow.scale
    linarith
  rw [Measure.map_apply (measurable_lengthOn _) measurableSet_Ioo,measure_eq_zero_iff_ae_notMem]
  filter_upwards [floor] with x hx
  exact fun ht => (low.trans (sum_le_sum fun e _ => hx e)).not_gt ht.2

private theorem sample_lower {A : Type*} [MeasurableSpace A] {m} (P : Measure A) (w : ℝ≥0∞)
    {f : A → Fin m → ℝ} (mf : Measurable f) {l : Fin m → ℝ} (hl : ∀ᵐ x ∂P, ∀ e, l e ≤ f x e) :
    ∀ᵐ x ∂w • P.map f, ∀ e, l e ≤ x e := by
  apply Measure.ae_smul_measure
  apply (ae_map_iff mf.aemeasurable ?_).mpr hl
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun e => measurableSet_le measurable_const (measurable_pi_apply e))

def sphereCheck (r : SphereRow) (c : FloorTable) : Bool :=
  metricCheck r.base c && decide (∀ e : Fin r.base.edges,
    c.num e ≤ r.base.weights[e.val].1 ∧ (∑ i : Fin r.dim, (r.entry e i.val)^2) ≤
      ((r.base.weights[e.val].1:ℤ)-c.num e)^2)

private theorem sphere_lower {r : SphereRow} {c : FloorTable} (ok : sphereCheck r c)
    (x : Sphere.E r.dim) (e : Fin r.base.edges) : edgeLower r.base c e ≤ r.metric x e := by
  simp only [sphereCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨nn,sq⟩ := ok.2 e
  have lb : (c.num e:ℝ) ≤ r.center e := by unfold SphereRow.center; exact_mod_cast nn
  have sn : ‖r.vector e‖^2 ≤ (r.center e-c.num e)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin r.dim, (r.entry e.val j.val:ℝ)^2) ≤ ((r.base.weights[e.val].1:ℝ)-c.num e)^2
    exact_mod_cast sq
  have bn : ‖r.vector e‖ ≤ r.center e-c.num e := by nlinarith [norm_nonneg (r.vector e)]
  have pr := Sphere.projection_bound (r.vector e) x
  rw [Real.norm_eq_abs] at pr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num [AffineRow.scale]) (Nat.cast_nonneg _))
  linarith only [bn,pr,neg_abs_le (Sphere.projection (r.vector e) x)]

theorem sphere_zero {r : SphereRow} {c : FloorTable} (ok : sphereCheck r c) (P : Measure (Sphere.E r.dim)) :
    (∑ C ∈ Mesh.cycles r.base.graph, (ENNReal.ofReal r.base.weight • P.map r.metric).map (lengthOn C))
      (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  have chk := ok
  simp only [sphereCheck,Bool.and_eq_true] at chk
  exact use_metric_check chk.1 _ (sample_lower P _ r.measurable_metric (Filter.Eventually.of_forall (sphere_lower ok)))

theorem sphere_law_zero {r : SphereRow} {c : FloorTable} (ok : sphereCheck r c) :
    (∑ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 :=
  sphere_zero (r:=r) (c:=c) ok (Sphere.reference r.dim)

theorem tilted_law_zero {r : TiltedRow} {c : FloorTable} (ok : sphereCheck r.sphere c) :
    (∑ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 :=
  sphere_zero (r:=r.sphere) (c:=c) ok (Sphere.tilted r.b)

def productCheck (r : ProductRow) (c : FloorTable) : Bool :=
  metricCheck r.base c && decide (∀ e : Fin r.base.edges,
    (c.num e:ℤ) + ∑ i : Fin r.shape.dim, |r.entry e.val i.val| ≤ r.base.weights[e.val].1)

theorem product_zero {r : ProductRow} {c : FloorTable} (ok : productCheck r c) :
    (∑ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply use_metric_check ok.1 _ (sample_lower _ _ r.measurable_metric _)
  refine Filter.Eventually.of_forall fun x e => ?_
  have lim : (c.num e:ℝ) + ∑ i : Fin r.shape.dim, |(r.entry e.val i.val:ℝ)| ≤ r.center e := by
    unfold ProductRow.center
    exact_mod_cast ok.2 e
  have off : |r.offset e x| ≤ ∑ i : Fin r.shape.dim, |(r.entry e.val i.val:ℝ)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (r.shape.noise.bounded i x) (abs_nonneg (r.entry e.val i.val:ℝ)))
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num [AffineRow.scale]) (Nat.cast_nonneg _))
  linarith only [lim,off,neg_abs_le (r.offset e x)]

def simplexCheck (r : SimplexRow) (c : FloorTable) : Bool :=
  metricCheck r.base c && decide (∀ (e : Fin r.base.edges) (i : Fin (r.dim+1)),
    c.num e ≤ (r.dim+1)*r.entry e i.val)

theorem simplex_zero {r : SimplexRow} {c : FloorTable} (ok : simplexCheck r c) :
    (∑ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  simp only [simplexCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply use_metric_check ok.1
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.mpr
  intro j _
  apply (ae_map_iff (r.measurable_metric j).aemeasurable ?_).mpr
  swap
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun e => measurableSet_le measurable_const (measurable_pi_apply e))
  filter_upwards [Simplex.ae_interior r.dim] with x hx e
  have convex : (c.num e:ℝ) ≤ ((r.dim:ℝ)+1)*Simplex.chart (fun i => (r.entry e.val i:ℝ)) j x := by
    have term (a : Fin (r.dim+1)) :
        Simplex.bary x a*(c.num e:ℝ) ≤
        Simplex.bary x a*(((r.dim:ℝ)+1)*(r.entry e (a+j).val:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ok.2 e (a+j)) (Simplex.bary_pos hx _).le
    have total := sum_le_sum (s:=univ) (fun a _ => term a)
    simp only [←sum_mul,Simplex.bary_sum,one_mul] at total
    unfold Simplex.chart
    rw [mul_sum]
    exact total.trans_eq (sum_congr rfl fun a _ => by ring)
  have factor : 0 ≤ AffineRow.scale/(r.base.edgeDen:ℝ) :=
    div_nonneg (by norm_num [AffineRow.scale]) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left convex factor).trans_eq ?_
  unfold SimplexRow.metric SimplexRow.factor
  ring

def sphereClear (r : SphereRow) : Prop :=
  (∑ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0

theorem sphereCleared {r : SphereRow} {c : FloorTable} (h : sphereCheck r c) : sphereClear r :=
  sphere_law_zero (r:=r) (c:=c) h

def productClear (r : ProductRow) : Prop :=
  (∑ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0

theorem productCleared {r : ProductRow} {c : FloorTable} (h : productCheck r c) : productClear r :=
  product_zero (r:=r) (c:=c) h

def simplexClear (r : SimplexRow) : Prop :=
  (∑ C ∈ Mesh.cycles r.base.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0

theorem simplexCleared {r : SimplexRow} {c : FloorTable} (h : simplexCheck r c) : simplexClear r :=
  simplex_zero (r:=r) (c:=c) h

def tiltedClear (r : TiltedRow) : Prop :=
  (one r.base.graph r.law).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0

theorem tiltedCleared {r : TiltedRow} {c : FloorTable} (h : sphereCheck r.sphere c) : tiltedClear r := by
  have oneMeasure {m n : ℕ} (G : Mesh.Edges m n) (μ : Measure (Fin m → ℝ)) :
      (one G μ).cycleMeasure = ∑ C ∈ Mesh.cycles G, μ.map (lengthOn C) := Fintype.sum_unique _
  unfold tiltedClear
  rw [oneMeasure]
  exact tilted_law_zero (r:=r) (c:=c) h

end DistinctCycleLengths.V2K14.Girth
