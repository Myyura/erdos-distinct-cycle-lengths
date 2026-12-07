module
public import DistinctCycleLengths.V2RationalApproximation

/-! Global capacity for arbitrary finite selections of rational boxes, with a
single smoothing interval for all types. -/
@[expose] public section
namespace DistinctCycleLengths.V2.Rounding
open Finset MeasureTheory Set Filter
open MetricFamily
open scoped Classical ENNReal
noncomputable section

def discount (d : ℚ) : ℚ := (1-d)/(1+d)

theorem discount_pos {d : ℚ} (hd : 0 < d) (hd' : d < 1) : 0 < discount d :=
  div_pos (sub_pos.mpr hd') (by positivity)

theorem discount_le_one {d : ℚ} (hd : 0 < d) : discount d ≤ 1 := by
  unfold discount
  rw [div_le_one (by positivity)]
  linarith

def row {m n : ℕ} (G : Mesh.Edges m n) (hc : Mesh.connectedOn G univ univ = true)
    (d : ℚ) (hd : 0 < d) (hd' : d < 1) (a : Fin m → ℤ) (w : ℚ) (hw : 0 ≤ w) :
    RationalRow where
  m := m
  n := n
  G := G
  connected := hc
  a e := (1+d^2)^a e
  positive e := zpow_pos (by positivity) _
  u := 1-d
  v := 1
  u_nonneg := sub_nonneg.mpr hd'.le
  uv := sub_lt_self _ hd
  mass := discount d*w
  mass_nonneg := mul_nonneg (discount_pos hd hd').le hw

def baseLength {m : ℕ} (d : ℚ) (a : Fin m → ℤ) (C : Finset (Fin m)) : ℝ :=
  lengthOn C (fun e => (↑(((1+d^2)^a e):ℚ):ℝ))

theorem row_density {m n : ℕ} (G : Mesh.Edges m n) (hc)
    (d : ℚ) (hd : 0 < d) (hd' : d < 1) (a : Fin m → ℤ) (w : ℚ) (hw : 0 ≤ w)
    (C : Finset (Fin m)) (t : ℝ) :
    (row G hc d hd hd' a w hw).density C t =
      ENNReal.ofReal (discount d) * (kernel d t
        (baseLength d a C) * ENNReal.ofReal w) := by
  let L := baseLength d a C
  have hL : (↑((row G hc d hd hd' a w hw).length C) : ℝ) = L := by
    simp [L,baseLength,RationalRow.length,row,lengthOn]
  have hL0 : 0 ≤ L := sum_nonneg (fun e _ => by push_cast; positivity)
  change _ = _ * (kernel d t L * _)
  unfold RationalRow.density RationalRow.band
  simp only [Rat.cast_mul,hL]
  change (Ico (↑(1-d : ℚ)*L) ((↑(1:ℚ):ℝ)*L)).indicator (fun _ => ENNReal.ofReal ((row G hc d hd hd' a w hw).height C)) t = _
  simp only [Rat.cast_sub,Rat.cast_one,one_mul]
  by_cases h : t ∈ Ico ((1-(d:ℝ))*L) L
  · rw [indicator_of_mem h]
    simp only [kernel,h,ite_true]
    rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/((d:ℝ)*L))]
    rw [← ENNReal.ofReal_mul (by exact_mod_cast (discount_pos hd hd').le)]
    congr 1
    unfold RationalRow.height
    simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,hL]
    change ↑(discount d * w)/(((↑(1:ℚ):ℝ)-↑(1-d:ℚ))*L) = _
    push_cast
    rw [sub_sub_cancel]
    ring
  · simp [kernel,h]

theorem table_cycle_eq {I : Type} [Fintype I] (rs : I → RationalRow) :
    (tableFamily rs).cycleMeasure = volume.withDensity
      (fun t => ∑ i, ∑ C ∈ Mesh.cycles (rs i).G, (rs i).density C t) := by
  ext s hs
  change (∑ i, ∑ C ∈ Mesh.cycles (rs i).G, (rs i).law.map (lengthOn C)) s = _
  rw [withDensity_apply _ hs,lintegral_finsetSum _ (fun i _ =>
    Finset.measurable_fun_sum _ (fun C _ => (rs i).measurable_density C)),Measure.finsetSum_apply]
  apply sum_congr rfl
  intro i _
  rw [Measure.finsetSum_apply,lintegral_finsetSum _ (fun C _ => (rs i).measurable_density C)]
  apply sum_congr rfl
  intro C hC
  rw [(rs i).law_cycle C ((Mesh.Subdivision.mem_cycles_iff _ _).mp hC).1.1,withDensity_apply _ hs]

variable {I : Type} [Fintype I] (F : MetricFamily I) (adm : F.Admissible)
    (d : ℚ) (hd : 0 < d) (hd' : d < 1) (S : ∀ i, Finset (Fin (F.edges i) → ℤ))
    (w : ∀ i, (Fin (F.edges i) → ℤ) → ℚ) (hw : ∀ i a, 0 ≤ w i a)

def rows (j : (i : I) × ↥(S i)) : RationalRow :=
  row (F.graph j.1) (adm j.1).2.1 d hd hd' j.2.val (w j.1 j.2.val) (hw _ _)

theorem rows_capacity (cap : F.cycleMeasure ≤ volume)
    (mass : ∀ i a, (w i a:ℝ) ≤ (F.law i).real (box (1+d^2) a)) :
    (tableFamily (rows F adm d hd hd' S w hw)).cycleMeasure ≤ volume := by
  rw [table_cycle_eq]
  apply le_trans (withDensity_mono (g := 1) (ae_of_all _ fun t => ?_)) (withDensity_one.le)
  simp only [Pi.one_apply,Fintype.sum_sigma]
  change ∑ i, ∑ a : ↥(S i), ∑ C ∈ Mesh.cycles (F.graph i),
    (row (F.graph i) (adm i).2.1 d hd hd' a.val (w i a.val) (hw _ _)).density C t ≤ 1
  simp_rw [row_density]
  by_cases ht : 0<t
  · simp_rw [← mul_sum]
    let W := window (d:ℝ) t
    let H := ENNReal.ofReal (1/((d:ℝ)*t))
    have density_bound :
        (∑ i, ∑ a : ↥(S i), ∑ C ∈ Mesh.cycles (F.graph i), kernel d t
          (baseLength d a.val C) * ENNReal.ofReal (w i a.val)) ≤
        H * F.cycleMeasure W := by
      unfold cycleMeasure
      rw [Measure.finsetSum_apply,mul_sum]
      apply sum_le_sum
      intro i _
      rw [sum_comm,Measure.finsetSum_apply,mul_sum]
      apply sum_le_sum
      intro C _
      rw [sum_coe_sort (S i) (fun a => kernel d t (baseLength d a C) * ENNReal.ofReal (w i a))]
      apply le_trans _ (box_kernel_sum_le (F.law i) hd hd' ht (S i) C)
      apply sum_le_sum
      intro a _
      apply mul_le_mul_right
      have := (adm i).1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (F.law i) (box (1+d^2) a))]
      exact ENNReal.ofReal_le_ofReal (mass i a)
    calc
      _ ≤ ENNReal.ofReal (discount d)*(H*volume W) := by gcongr; exact density_bound.trans (mul_le_mul_right (cap W) _)
      _ = 1 := by
        rw [show H*volume W = _ from window_budget (by exact_mod_cast hd) (by exact_mod_cast hd') ht,
          ← ENNReal.ofReal_mul (by exact_mod_cast (discount_pos hd hd').le)]
        unfold discount
        push_cast
        rw [div_mul_div_cancel₀ (by positivity),(div_self (by exact_mod_cast (sub_pos.mpr hd').ne')),ENNReal.ofReal_one]
  · have zero (i : I) (a : ↥(S i)) (C : Finset (Fin (F.edges i))) (hC : C ∈ Mesh.cycles (F.graph i)) :
        kernel d t (baseLength d a.val C) = 0 := by
      have pos : 0 < baseLength d a.val C :=
        sum_pos (fun e _ => by push_cast; positivity) ((Mesh.Subdivision.mem_cycles_iff _ _).mp hC).1.1
      have neg : ¬ t ∈ Ico ((1-(d:ℝ))*baseLength d a.val C) (baseLength d a.val C) :=
        fun h => ht ((mul_pos (by exact_mod_cast sub_pos.mpr hd') pos).trans_le h.1)
      simp [kernel,neg]
    apply le_trans (le_of_eq ?_) zero_le_one
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro C hC
    simp [zero i a C hC]


end
end DistinctCycleLengths.V2.Rounding
