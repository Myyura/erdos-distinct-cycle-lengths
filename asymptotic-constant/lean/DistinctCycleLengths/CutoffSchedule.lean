module

public import DistinctCycleLengths.CutoffExpectations
public import DistinctCycleLengths.CutoffMeasurable

/-! Independent deletion clocks on consecutive intervals of unequal lengths.
A finite product on labelled edges supplies the full law of the process. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

variable {m : ℕ} (dt : ℕ → ℝ) (w : Fin m → ℝ)
def clockLaw : (t : ℕ) → History m t → ℝ
  | 0,_ => 1
  | t+1,h => clockMass (survival (dt t) w) (h 0) * clockLaw t (Fin.tail h)

def expectAt {t} (f : History m t → ℝ) := ∑ h, clockLaw dt w t h * f h

theorem clockLaw_nonneg (dp : ∀ i, 0 ≤ dt i) (wp : ∀ e, 0 ≤ w e) (t : ℕ) (h : History m t) :
    0 ≤ clockLaw dt w t h := by
  induction t with
  | zero => exact zero_le_one
  | succ t ih =>
    apply mul_nonneg _ (ih _)
    apply clock_nonneg (fun _ => (Real.exp_pos _).le)
    exact fun e => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (dp t)) (wp e))

theorem measurable_clockLaw (t : ℕ) (h : History m t) : Measurable (fun w => clockLaw dt w t h) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    apply Measurable.mul _ (ih _)
    unfold clockMass
    apply Finset.measurable_fun_prod
    intro e _
    cases h 0 e <;> simp [bern,survival] <;> fun_prop

theorem expectAt_step (t : ℕ) (f : History m (t+1) → ℝ) :
    expectAt dt w f = expectAt dt w (fun h : History m t => ∑ x, clockMass (survival (dt t) w) x*f (Fin.cons x h)) := by
  unfold expectAt
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Fin m → Bool)).sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change clockLaw dt w (t+1) (Fin.cons x h)* f (Fin.cons x h) = _
  simp only [clockLaw,Fin.cons_zero,Fin.tail_cons]
  ring

theorem expectAt_const (t : ℕ) (a : ℝ) : expectAt dt w (fun _ : History m t => a) = a := by
  induction t with
  | zero => simp [expectAt,clockLaw]
  | succ t ih =>
    rw [expectAt_step]
    simpa only [← sum_mul,clock_total,one_mul] using ih

theorem expectAt_mono (dp : ∀ i, 0 ≤ dt i) (wp : ∀ e, 0 ≤ w e) {t : ℕ}
    {f g : History m t → ℝ} (le : ∀ h, f h ≤ g h) : expectAt dt w f ≤ expectAt dt w g :=
  sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (le h) (clockLaw_nonneg dt w dp wp t h)

theorem expectAt_linear {t : ℕ} (f g : History m t → ℝ) (a : ℝ) :
    expectAt dt w (fun h => f h - a*g h) = expectAt dt w f - a*expectAt dt w g := by
  simp [expectAt,mul_sub,mul_sum,sum_sub_distrib,mul_left_comm]

theorem expectAt_survive (t : ℕ) (C : Finset (Fin m)) :
    expectAt dt w (fun h : History m t => if ∀ e ∈ C, ∀ j, h j e = true then 1 else 0) =
      Real.exp (-(∑ i ∈ range t,dt i)*(∑ e ∈ C, w e)) := by
  induction t with
  | zero => simp [expectAt,clockLaw]
  | succ t ih =>
    rw [expectAt_step]
    have byHist (h : History m t) : (∑ x, clockMass (survival (dt t) w) x *
        (if ∀ e ∈ C, ∀ i, (Fin.cons x h : History m (t+1)) i e=true then 1 else 0)) =
        Real.exp (-dt t*(∑ e ∈ C,w e)) * (if ∀ e ∈ C, ∀ s, h s e=true then 1 else 0) := by
      by_cases past : ∀ e ∈ C, ∀ s, h s e=true
      · have eq (x : Fin m → Bool) : (∀ e ∈ C, ∀ i, (Fin.cons x h : History m (t+1)) i e=true) ↔ ∀ e ∈ C, x e=true := by
          exact ⟨fun z e he => z e he 0,fun z e he => Fin.cases (z e he) (past e he)⟩
        simp only [eq,mul_ite,mul_one,mul_zero]
        split
        · convert (clock_survive (survival (dt t) w) C).trans (survival_product (dt t) w C) using 2
          split <;> rfl
        · contradiction
      · have miss (x : Fin m → Bool) : ¬ ∀ e ∈ C, ∀ i, (Fin.cons x h : History m (t+1)) i e=true :=
          fun z => past (fun e he s => z e he s.succ)
        simp only [miss,past,ite_false,mul_zero,sum_const_zero]
    simp_rw [byHist]
    have scale (a : ℝ) (f : History m t → ℝ) : expectAt dt w (fun h => a*f h) = a*expectAt dt w f := by
      simp [expectAt,mul_left_comm,mul_sum]
    rw [scale,ih,← Real.exp_add,sum_range_succ]
    congr 1; ring

end
end DistinctCycleLengths.Mesh.Cutoff
