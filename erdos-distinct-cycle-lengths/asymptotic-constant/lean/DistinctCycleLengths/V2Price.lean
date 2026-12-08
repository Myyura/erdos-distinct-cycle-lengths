module

public import DistinctCycleLengths.MeshRoundedLaw
public import DistinctCycleLengths.MeshPoissonIntegral
public import DistinctCycleLengths.MeshBoundedBlocks

/-! Finite dual slot charges and their Poisson interpolation in the proof of
the optimal-price theorem. Slot zero pays for rank lost at contraction. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset MeasureTheory Mesh Mesh.Poisson Mesh.BlockSplit Mesh.EarCount MetricFamily
open scoped BigOperators Classical
noncomputable section

abbrev Slots (k : ℕ) := Fin (4*k^2)

/-- A feasible dual row system in the normalization with edge cost `1/k`. -/
def SlotDualFeasible (k : ℕ) (z : Slots k → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∀ b : MeshBlock k,
    2*(blockRank b : ℝ) - (blockEdges b : ℝ)/k ≤ ∑ j, (multiplicity b j : ℝ)*z j

def poissonPrice (k : ℕ) (z : Slots k → ℝ) (t : ℝ) : ℝ :=
  2*Poisson.mass (k*t) 0 + ∑ j, z j * Poisson.mass (k*t) (j.val+1)

theorem poissonPrice_continuous (k : ℕ) (z : Slots k → ℝ) : Continuous (poissonPrice k z) := by
  unfold poissonPrice Poisson.mass
  fun_prop

theorem poissonPrice_bounds {k : ℕ} {z : Slots k → ℝ}
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonPrice k z t ∧ poissonPrice k z t ≤ 2 := by
  have hp : 0 ≤ (k:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht
  have hm := mass_nonneg hp
  refine ⟨add_nonneg (mul_nonneg (by norm_num) (hm 0))
    (sum_nonneg fun j _ => mul_nonneg (hz j).1 (hm _)), ?_⟩
  have totals : Poisson.mass (k*t) 0 + (∑ j : Slots k, Poisson.mass (k*t) (j.val+1)) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Poisson.mass (k*t) (j+1)), add_comm, ← sum_range_succ']
    exact sum_le_hasSum _ (fun j _ => hm j) (mass_hasSum _)
  calc
    poissonPrice k z t ≤ 2*Poisson.mass (k*t) 0 + ∑ j : Slots k, 2*Poisson.mass (k*t) (j.val+1) :=
      add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hz j).2 (hm _))
    _ ≤ 2 := by rw [← mul_sum, ← mul_add]; linarith

theorem poissonPrice_integral {k : ℕ} (hk : 0 < k) (z : Slots k → ℝ) :
    IntegrableOn (poissonPrice k z) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0:ℝ), poissonPrice k z t) = (∑ j, z j)/(k:ℝ) + 2/k := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have h0 := (slot_integrable kp 0).const_mul (2:ℝ)
  have hi (j : Slots k) := (slot_integrable kp (j.val+1)).const_mul (z j)
  refine ⟨h0.add (integrable_finsetSum _ fun j _ => hi j), ?_⟩
  unfold poissonPrice
  rw [integral_add h0 (integrable_finsetSum _ fun j _ => hi j),
    integral_finsetSum _ (fun j _ => hi j),integral_const_mul,
    slot_integral kp]
  simp_rw [integral_const_mul,slot_integral kp, mul_one_div]
  rw [← sum_div,add_comm]

/-- Deterministic inequality before averaging over the independent edge clocks. -/
theorem rounded_price_cover {k m n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (G : Edges m n) (hb : BoundedBlocks G k) (w : Fin m → ℕ)
    {z : Slots k → ℝ} (hz : SlotDualFeasible k z) :
    2*((m+1-n : ℕ):ℝ) ≤ (∑ e, (w e : ℝ))/k +
      (2*(roundedSlot G w 0 : ℝ) + ∑ j, (roundedSlot G w (j.val+1) : ℝ)*z j) := by
  obtain ⟨x,hload,hbill⟩ := sample_rows_bounded G w hk hn hb
  have hrows := sum_le_sum (s := univ) (fun (b : MeshBlock k) _ =>
    mul_le_mul_of_nonneg_left (hz.2 b) (Nat.cast_nonneg (x b)))
  have rows : 2*(rankBill x : ℝ) - (edgeBill x : ℝ)/k ≤ ∑ j, (load x j : ℝ)*z j := by
    dsimp only [rankBill,edgeBill,load]
    push_cast
    rw [mul_sum,sum_div,← sum_sub_distrib]
    simp_rw [sum_mul]
    rw [sum_comm]
    convert hrows using 1
    · apply sum_congr rfl; intro b _; ring
    · apply sum_congr rfl; intro b _; rw [mul_sum]
      apply sum_congr rfl; intro j _; ring
  have cap := sum_le_sum (s := univ) (fun (j : Slots k) _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hload j) : (load x j : ℝ) ≤ _) (hz.1 j))
  have h' : 2*(k:ℝ)*((m+1-n:ℕ):ℝ) + (edgeBill x : ℝ) ≤
      (∑ e, (w e : ℝ)) + 2*k*((rankBill x : ℝ)+(roundedSlot G w 0 : ℝ)) := by
    exact_mod_cast hbill
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have aux := (div_le_div_iff_of_pos_right kp).mpr h'
  rw [add_div,add_div] at aux
  have cancel (t : ℝ) : 2*(k:ℝ)*t/k=2*t := by field_simp
  rw [cancel,cancel] at aux
  linarith only [rows,cap,aux]

/-- Poisson interpolation pays each actual metric graph whose cyclic blocks
have at most `k²` cycles. No capacity or randomness assumption on the
input graph's own lengths is needed. -/
theorem poissonPrice_cover {k m n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (G : Edges m n) (hb : BoundedBlocks G k) (l : Fin m → ℝ)
    (hl : ∀ e, 0 < l e) {z : Slots k → ℝ} (hz : SlotDualFeasible k z) :
    2*((m+1-n:ℕ):ℝ) - lengthOn univ l ≤ ∑ C ∈ cycles G, poissonPrice k z (lengthOn C l) := by
  let μ := Measure.dirac l
  have pos : ∀ᵐ x ∂μ, ∀ e, 0 < x e := by simpa [μ] using hl
  let mean (f : samples k m → ℝ) := ∑ a, weight μ a * f a
  have add (f g : samples k m → ℝ) : mean (fun a => f a + g a) = mean f + mean g := by
    simp [mean,mul_add,sum_add_distrib]
  have scal (c : ℝ) (f : samples k m → ℝ) : mean (fun a => c*f a) = c*mean f := by
    simp [mean,mul_sum,mul_left_comm]
  have cols (f : Slots k → samples k m → ℝ) :
      mean (fun a => ∑ j, f j a) = ∑ j, mean (f j) := by
    simp only [mean,mul_sum]; rw [sum_comm]
  let slot (j : ℕ) (a : samples k m) : ℝ := roundedSlot G (fun e => (a e).val) j
  let cost (a : samples k m) : ℝ := ∑ e, ((a e).val : ℝ)
  have slots (j) (hj : j ≤ 4*k^2) :
      mean (slot j) = ∑ C ∈ cycles G, Poisson.mass (k * lengthOn C l) j := by
    simpa [mean,slot,μ] using weighted_slot G k j hj μ pos
  have costs : mean cost ≤ (k:ℝ)*lengthOn univ l := by
    have h := scaled_cost k μ pos (integrable_dirac (by simp))
    simpa [mean,cost,μ] using h
  have avg := sum_le_sum (s := univ) (fun (a : samples k m) _ =>
    mul_le_mul_of_nonneg_left
      (rounded_price_cover hk hn G hb (fun e => (a e).val) hz) (weight_nonneg μ pos a))
  change mean (fun _ => 2*((m+1-n:ℕ):ℝ)) ≤
    mean (fun a => cost a/k + (2*slot 0 a + ∑ j, slot (j.val+1) a*z j)) at avg
  have constMean (c : ℝ) : mean (fun _ => c) = c := by
    simp [mean,← sum_mul, weight_total k μ pos,μ]
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have mc : mean (fun a => cost a/k) ≤ lengthOn univ l := by
    simp only [div_eq_inv_mul,scal]
    rw [← div_eq_inv_mul,div_le_iff₀ kp]
    simpa [mul_comm] using costs
  rw [constMean,add,add,scal,cols] at avg
  have eqj (j : Slots k) :
      mean (fun a => slot (j.val+1) a*z j) = z j*(∑ C ∈ cycles G, Poisson.mass (k*lengthOn C l) (j.val+1)) := by
    simpa only [mul_comm (slot _ _) (z j),scal] using congrArg (fun x => z j*x) (slots (j.val+1) (by have := j.isLt; omega))
  simp_rw [eqj] at avg
  rw [slots 0 (Nat.zero_le _)] at avg
  have eq : (∑ C ∈ cycles G, poissonPrice k z (lengthOn C l)) =
      2*(∑ C ∈ cycles G, Poisson.mass (k*lengthOn C l) 0) +
        ∑ j, z j*(∑ C ∈ cycles G, Poisson.mass (k*lengthOn C l) (j.val+1)) := by
    simp only [poissonPrice,sum_add_distrib,mul_sum]
    rw [sum_comm (s := cycles G) (t := univ)]
  rw [eq]
  linarith only [avg,mc]

end
end DistinctCycleLengths.V2
