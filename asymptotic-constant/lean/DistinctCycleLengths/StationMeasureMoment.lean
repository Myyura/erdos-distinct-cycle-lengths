module
public import DistinctCycleLengths.StationIntervals
public import DistinctCycleLengths.MetricFamilies

/-! Integration of the short-cycle count under the actual metric laws. The
station moment follows by summing the square inequality in each occupied
tour interval and then using the original cycle capacity. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset MeasureTheory MetricFamily Mesh
open scoped Classical ENNReal

/-- Twice the number of pairs of selected paths coming from different
stations in the same interval. The summands are ordered by station. -/
def orderedPairs {I : Type*} [Fintype I] (tags : I → ℕ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, if tags i=tags j ∧ i≠j then x i * x j else 0

theorem interval_moment {I : Type*} [Fintype I] (tags : I → ℕ) (x : I → ℝ) {h : ℝ}
    (low : ∀ i, 0≤x i) (high : ∀ i,x i≤h) :
    h*(∑ i,x i) ≤ h^2*((univ.image tags).card:ℝ)+orderedPairs tags x := by
  let B := univ.image tags
  let fiber (b : ℕ) := univ.filter fun i => tags i=b
  let load (b : ℕ) := ∑ i ∈ fiber b,x i
  have partition (f : I → ℝ) :
      (∑ b ∈ B, ∑ i ∈ fiber b,f i) = ∑ i,f i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem tags (mem_univ i)) f
  have square (b : ℕ) : (load b)^2 =
      ∑ i ∈ fiber b,(x i)^2 + ∑ i ∈ fiber b, ∑ j, if tags i=tags j ∧ i≠j then x i*x j else 0 := by
    rw [← sum_add_distrib,pow_two]
    unfold load
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have lab : tags i=b := (mem_filter.mp hi).2
    rw [mul_sum,← sum_filter]
    let D := univ.filter fun j => tags i=tags j ∧ i≠j
    have di : i ∉ D := by simp [D]
    have union : fiber b = insert i D := by
      ext j
      simp only [fiber,D,mem_filter,mem_univ,true_and,mem_insert,lab]
      constructor
      · intro eq; by_cases ji : j=i
        · exact Or.inl ji
        · exact Or.inr ⟨eq.symm,Ne.symm ji⟩
      · rintro (rfl|⟨eq,_⟩)
        · exact lab
        · exact eq.symm
    rw [union,sum_insert di,pow_two]
  have diag : ∑ i,(x i)^2 ≤ h*∑ i,x i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by simpa [pow_two] using mul_le_mul_of_nonneg_right (high i) (low i))
  have bound := sum_le_sum (s:=B) (fun b _ => show 2*h*load b ≤ h^2+(load b)^2 by nlinarith only [sq_nonneg (load b-h)])
  simp only [← mul_sum, square, sum_add_distrib, sum_const, nsmul_eq_mul] at bound
  change 2*h*(∑ b ∈ B,∑ i ∈ fiber b,x i) ≤ _ at bound
  rw [partition,partition,partition] at bound
  unfold orderedPairs
  change _ ≤ h^2*(B.card:ℝ)+_
  linarith

def shortCount {m n : ℕ} (G : Edges m n) (b : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ c ∈ cycles G,(Set.Icc 0 b).indicator (fun _ : ℝ => (1:ℝ)) (lengthOn c x)

theorem short_integrable {m n : ℕ} (G : Edges m n) (b : ℝ) (μ : Measure (Fin m → ℝ))
    [IsFiniteMeasure μ] : Integrable (shortCount G b) μ := by
  unfold shortCount
  apply integrable_finsetSum
  intro c _
  apply ((integrable_const (μ:=μ) (1:ℝ)).indicator
    ((measurableSet_Icc (a:=(0:ℝ)) (b:=b)).preimage (measurable_lengthOn c))).congr
  exact Filter.Eventually.of_forall (fun x => by by_cases hx : lengthOn c x ∈ Set.Icc 0 b <;> simp [hx])

theorem short_capacity {I : Type*} [Fintype I] (F : MetricFamily I) (adm : F.Admissible)
    (cap : F.cycleMeasure ≤ volume) {b : ℝ} (hp : 0 ≤ b) :
    ∑ i, ∫ x, shortCount (F.graph i) b x ∂F.law i ≤ b := by
  let S := Set.Icc (0:ℝ) b
  have (i : I) : IsFiniteMeasure (F.law i) := (adm i).1
  have localInt (i : I) (c : Finset (Fin (F.edges i))) :
      Integrable (fun x => S.indicator (fun _ : ℝ => (1:ℝ)) (lengthOn c x)) (F.law i) := by
    apply ((integrable_const (μ:=F.law i) (1:ℝ)).indicator
      ((measurableSet_Icc (a:=(0:ℝ)) (b:=b)).preimage (measurable_lengthOn c))).congr
    exact Filter.Eventually.of_forall (fun x => by by_cases hx : lengthOn c x ∈ S <;> simp [S] at hx ⊢ <;> simp_all [Set.indicator])
  have eq (i : I) (c : Finset (Fin (F.edges i))) :
      (∫ x,S.indicator (fun _ : ℝ => (1:ℝ)) (lengthOn c x) ∂F.law i) =
      ((F.law i).map (lengthOn c)).real S := by
    rw [← integral_map (measurable_lengthOn c).aemeasurable
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable,
      integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]
  have value (i : I) : (∫ x,shortCount (F.graph i) b x ∂F.law i) =
      ∑ c ∈ cycles (F.graph i),((F.law i).map (lengthOn c)).real S := by
    unfold shortCount
    rw [integral_finsetSum _ (fun c _ => localInt i c)]
    exact sum_congr rfl (fun c _ => eq i c)
  simp_rw [value]
  have fin1 (i : I) (c : Finset (Fin (F.edges i))) : (F.law i).map (lengthOn c) S ≠ ⊤ :=
    measure_ne_top _ _
  have fin2 (i : I) : (∑ c ∈ cycles (F.graph i),(F.law i).map (lengthOn c)) S ≠ ⊤ :=
    measure_ne_top _ _
  have budget := ENNReal.toReal_mono (show volume S ≠ ⊤ from measure_Icc_lt_top.ne) (cap S)
  unfold MetricFamily.cycleMeasure at budget
  rw [Measure.finsetSum_apply _ _ S,ENNReal.toReal_sum (fun i _ => fin2 i)] at budget
  simp_rw [Measure.finsetSum_apply _ _ S,ENNReal.toReal_sum (fun c _ => fin1 _ c)] at budget
  change _ ≤ b
  have realVol : (volume S).toReal = b := by
    change volume.real (Set.Icc 0 b) = b
    rw [Real.volume_real_Icc_of_le hp,sub_zero]
  rw [realVol] at budget
  exact budget

end DistinctCycleLengths.Stations
