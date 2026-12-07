module
public import DistinctCycleLengths.V2K14SphereMoments

/-! The positive coordinate cap of the unit ball, sliced perpendicular to
the first coordinate. Every section is an ordinary ball in one less dimension. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Finset Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section

def split {d : ℕ} (x : E (d+1)) : ℝ × E d := (x 0,WithLp.toLp 2 fun i : Fin d => x i.succ)

theorem split_preserves (d : ℕ) : MeasurePreserving (split (d := d)) volume
    ((volume : Measure ℝ).prod (volume : Measure (E d))) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin (d+1)))
  have h' := ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin d))).comp h
  convert h' using 1
  funext x
  apply Prod.ext
  · rfl
  · ext i
    change x i.succ = x (Fin.succAbove 0 i)
    simp

theorem split_norm {d} (x : E (d+1)) : ‖x‖^2 = (split x).1^2 + ‖(split x).2‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,split]

def cap (d : ℕ) (t : ℝ) : Set (ℝ × E d) :=
  {p | 0 < p.1 ∧ p.1^2+‖p.2‖^2 < 1 ∧ t^2*(p.1^2+‖p.2‖^2) < p.1^2}

theorem cap_measurable (d : ℕ) (t : ℝ) : MeasurableSet (cap d t) := by
  have m : Measurable (fun p : ℝ × E d => p.1^2+‖p.2‖^2) := by fun_prop
  exact (measurableSet_lt measurable_const measurable_fst).inter <| (measurableSet_lt m measurable_const).inter
    (measurableSet_lt (measurable_const.mul m) (measurable_fst.pow_const 2))

def axis (d : ℕ) : E (d+1) := EuclideanSpace.single 0 1

theorem cap_preimage {d} {t : ℝ} (ht : 0 ≤ t) :
    split ⁻¹' cap d t = projection (axis d) ⁻¹' Ioi t ∩ ball (d+1) := by
  ext x
  have normSq := split_norm x
  change (0 < (split x).1 ∧ (split x).1^2+‖(split x).2‖^2<1 ∧ t^2*((split x).1^2+‖(split x).2‖^2)<(split x).1^2) ↔ _
  rw [← normSq]
  change (0 < x 0 ∧ ‖x‖^2 < 1 ∧ t^2*‖x‖^2 < (x 0)^2) ↔ t < projection (axis d) x ∧ x ∈ ball _
  have proj : projection (axis d) x = (x 0)/‖x‖ := by
    simp [projection,axis,direction,EuclideanSpace.inner_single_left,div_eq_inv_mul]
  rw [proj]
  change _ ↔ t < x 0 / ‖x‖ ∧ dist x 0 < 1
  rw [dist_zero_right]
  by_cases z : x = 0
  · subst x
    simp [ht.not_gt]
  have pos := norm_pos_iff.mpr z
  rw [lt_div_iff₀ pos,← mul_pow]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨lt_of_pow_lt_pow_left₀ 2 a.le c,by nlinarith only [b,pos]⟩
  · rintro ⟨a,b⟩
    exact ⟨(mul_nonneg ht pos.le).trans_lt a,by nlinarith only [b,pos, mul_pos (sub_pos.mpr b) (by linarith : 0 < 1+‖x‖)],
      pow_lt_pow_left₀ a (mul_nonneg ht pos.le) (by decide)⟩

def sectionSq (t u : ℝ) : ℝ :=
  if u ∈ Ioo 0 t then u^2*(1-t^2)/t^2 else if u ∈ Ico t 1 then 1-u^2 else 0

theorem section_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (ho : t < 1) (u : ℝ) :
    Prod.mk u ⁻¹' cap d t = Metric.ball (0 : E d) (Real.sqrt (sectionSq t u)) := by
  ext z
  simp only [Set.mem_preimage,cap,Set.mem_ofPred_eq,Metric.mem_ball,dist_zero_right]
  have t2 : 0 < t^2 := sq_pos_of_pos ht
  have small : 0 < 1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ho) (by linarith : 0 < 1+t)]
  by_cases lo : u ∈ Ioo 0 t
  · obtain ⟨up,ut⟩ := lo
    rw [sectionSq,ite_eq_left (show u ∈ Ioo 0 t from ⟨up,ut⟩),Real.lt_sqrt (norm_nonneg _),
      lt_div_iff₀ t2]
    have us := pow_lt_pow_left₀ ut up.le (by decide : 2 ≠ 0)
    constructor
    · rintro ⟨_,_,h⟩
      nlinarith only [h]
    · intro h
      have c : t^2*(u^2+‖z‖^2) < u^2 := by nlinarith only [h]
      refine ⟨up,?_,c⟩
      apply (lt_of_mul_lt_mul_left (a := t^2) _ (by positivity))
      nlinarith only [c,us]
  · by_cases mid : u ∈ Ico t 1
    · obtain ⟨tu,uo⟩ := mid
      rw [sectionSq,ite_eq_right lo,ite_eq_left (show u ∈ Ico t 1 from ⟨tu,uo⟩),Real.lt_sqrt (norm_nonneg _)]
      constructor
      · rintro ⟨_,h,_⟩
        linarith only [h]
      · intro h
        have one : u^2+‖z‖^2<1 := by linarith only [h]
        refine ⟨ht.trans_le tu,one,?_⟩
        calc t^2*(u^2+‖z‖^2) < t^2*1 := mul_lt_mul_of_pos_left one t2
             _ ≤ u^2 := by simpa using pow_le_pow_left₀ ht.le tu 2
    · rw [sectionSq,ite_eq_right lo,ite_eq_right mid,Real.sqrt_zero]
      simp only [(norm_nonneg z).not_gt,iff_false,not_and]
      intro up one _
      have uo : u < 1 := by nlinarith only [up,one,sq_nonneg ‖z‖]
      exact (lt_or_ge u t).elim (fun ut => lo ⟨up,ut⟩) (fun tu => mid ⟨tu,uo⟩)

end
end DistinctCycleLengths.V2K14Fixed.Sphere
