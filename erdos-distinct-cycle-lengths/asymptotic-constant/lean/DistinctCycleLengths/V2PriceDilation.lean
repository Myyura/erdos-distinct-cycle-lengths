module

public import DistinctCycleLengths.V2PriceCap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integrating the finite graphical inequality over a common dilation of
all edge lengths turns each point evaluation into a primitive increment. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset Set MeasureTheory Mesh Mesh.BlockSplit MetricFamily
open scoped BigOperators Classical
noncomputable section

def poissonPrimitive (k : ℕ) (z : Slots k → ℝ) (t : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..max t 0, poissonPrice k z v

theorem poissonPrice_dilation_cover {k m n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (G : Edges m n) (hb : BoundedBlocks G k) (x : Fin m → ℝ)
    (hx : ∀ e, 0 < x e) {z : Slots k → ℝ} (hz : SlotDualFeasible k z)
    {d : ℝ} (hd : 0 < d) :
    2*((m+1-n:ℕ):ℝ) - (1+d)*lengthOn univ x ≤
      ∑ C ∈ cycles G,
        (poissonPrimitive k z (lengthOn C x + d*lengthOn C x) -
          poissonPrimitive k z (lengthOn C x))/(d*lengthOn C x) := by
  let L := fun C => lengthOn C x
  let p := poissonPrice k z
  have cp : Continuous p := poissonPrice_continuous k z
  let lhs := 2*((m+1-n:ℕ):ℝ) - (1+d)*L univ
  have lpos (C) (hC : C ∈ cycles G) : 0 < L C :=
    sum_pos (fun e _ => hx e) (((Mesh.Subdivision.mem_cycles_iff G C).mp hC).1.1)
  have scale (t : ℝ) (C) : lengthOn C (fun e => t*x e) = t*L C := by
    simp only [lengthOn,L,mul_sum]
  have integr (C) : IntervalIntegrable (fun t => p (t*L C)) volume 1 (1+d) :=
    (cp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have bound (t : ℝ) (ht : t ∈ Icc 1 (1+d)) : lhs ≤ ∑ C ∈ cycles G, p (t*L C) := by
    have h := poissonPrice_cover hk hn G hb (fun e => t*x e)
      (fun e => mul_pos (lt_of_lt_of_le zero_lt_one ht.1) (hx e)) hz
    simp only [scale] at h
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ht.2
      (sum_nonneg fun e _ => (hx e).le)) _) h
  have avg := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => lhs)
    (g := fun t => ∑ C ∈ cycles G, p (t*L C)) (show (1:ℝ) ≤ 1+d by linarith)
    intervalIntegrable_const ((continuous_finsetSum _ (fun C _ => cp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_const,intervalIntegral.integral_finsetSum (fun C _ => integr C),
    smul_eq_mul,add_sub_cancel_left] at avg
  change lhs ≤ _
  calc
    lhs ≤ (∑ C ∈ cycles G, ∫ t in (1:ℝ)..1+d, p (t*L C))/d :=
      (le_div_iff₀ hd).mpr (by linarith only [avg])
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro C hC
      have hp := lpos C hC
      have hp' : 0 ≤ L C + d*L C := by positivity
      rw [intervalIntegral.integral_comp_mul_right p hp.ne']
      change _ = (poissonPrimitive k z (L C+d*L C) - poissonPrimitive k z (L C))/(d*L C)
      rw [poissonPrimitive,poissonPrimitive,max_eq_left hp',max_eq_left hp.le,
        intervalIntegral.integral_interval_sub_left (cp.intervalIntegrable _ _) (cp.intervalIntegrable _ _)]
      rw [one_mul,add_mul,one_mul,smul_eq_mul]
      ring

end
end DistinctCycleLengths.V2
