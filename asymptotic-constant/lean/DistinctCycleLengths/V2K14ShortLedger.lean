module
public import DistinctCycleLengths.CurrentLedgerWindow
public import DistinctCycleLengths.V2K14ShortGridData

/-! Four nested short prefixes of the K14 grid for the decimal 1.5752. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.Short
open Finset MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

private theorem checked : checkPrefix 895 0 0 cells = true := by
  have starts : ∃ tail, cells = initialCells ++ tail := by
    unfold cells initialCells
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,eq⟩ := starts
  rw [eq,check_append _ _ _ _ _ prefix_length]
  exact initial_checked

private theorem decode (n offset : ℕ) (x : ℤ) (cs : List (ℤ × ℤ))
    (hc : checkPrefix n offset x cs = true) {i : ℕ} (inside : i<n) :
    ceilingAt x cs i + 10^18*(units (offset+i):ℤ) ≤ scale := by
  induction n generalizing offset x cs i with
  | zero => omega
  | succ n ih =>
    cases cs with
    | nil => simp [checkPrefix] at hc
    | cons r cs =>
      obtain ⟨d,c⟩ := r
      simp only [checkPrefix,Bool.and_eq_true,decide_eq_true_eq] at hc
      cases i with
      | zero => simpa [ceilingAt] using (show scale+x+d-c+10^18*(units offset:ℤ)≤scale by linarith [hc.1])
      | succ i =>
        have h := ih (offset+1) (x+d) cs hc.2 (show i<n by omega)
        simpa only [ceilingAt,show offset+1+i=offset+(i+1) by omega] using h

theorem short_ledger (i : ℕ) :
    ceilingAt 0 cells i + 10^18*(units i:ℤ) ≤ scale := by
  by_cases hi : i<895
  · simpa using (decode 895 0 0 cells checked hi)
  · have z : units i=0 := by
      unfold units
      apply sum_eq_zero
      intro j _
      have lim : stop j ≤ 895 := by fin_cases j <;> decide
      exact ite_eq_right (by omega)
    simpa [z] using ceiling_le combined_cells i

def mass (j : Fin 4) : ℝ := (weight j:ℝ)/100000
def edge (j : Fin 4) : ℝ := (stop j:ℝ)*cellWidth
def stepDensity (j : Fin 4) (t : ℝ) : ℝ≥0∞ :=
  (Set.Iio (edge j)).indicator (fun _ => ENNReal.ofReal (mass j)) t
def density (t : ℝ) : ℝ≥0∞ := ∑ j : Fin 4, stepDensity j t

theorem step_measurable (j : Fin 4) : Measurable (stepDensity j) :=
  measurable_const.indicator measurableSet_Iio

theorem stop_bounds (i : Fin 4) : 4/3 ≤ edge i ∧ edge i < 2 := by
  fin_cases i <;> norm_num [edge,stop,cellWidth,Matrix.cons_val_succ]

theorem nonneg_mass (i : Fin 4) : 0 ≤ mass i := by unfold mass; positivity

theorem density_eq (t : ℝ) :
    density t = ENNReal.ofReal ((units ⌊t/cellWidth⌋₊:ℝ)/100000) := by
  have wpos : 0<cellWidth := by norm_num [cellWidth]
  have cut (i : Fin 4) : ⌊t/cellWidth⌋₊ < stop i ↔ t<edge i := by
    have hp : 0<stop i := by fin_cases i <;> decide
    exact (Nat.floor_lt' hp.ne').trans (div_lt_iff₀ wpos)
  unfold density units
  push_cast
  rw [Finset.sum_div,ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro i _
    by_cases lt : t<edge i
    · simp [stepDensity,Set.mem_Iio,lt,(cut i).mpr lt,mass]
    · simp [stepDensity,Set.mem_Iio,lt,show ¬ ⌊t/cellWidth⌋₊<stop i from mt (cut i).mp lt]
  · intro i _
    positivity

theorem budget (t : ℝ) : ledgerEnvelope t + density t ≤ 1 := by
  let i := ⌊t/cellWidth⌋₊
  have integer := short_ledger i
  have cap : (ceilingAt 0 cells i:ℝ) + 10^18*(units i:ℝ) ≤ (scale:ℝ) := by exact_mod_cast integer
  have tot : units i ≤ 100000 := by
    calc
      units i ≤ ∑ j : Fin 4, weight j := sum_le_sum fun j _ => by split_ifs <;> omega
      _ ≤ 100000 := by decide +kernel
  rw [density_eq]
  change ENNReal.ofReal ((ceilingAt 0 cells i:ℝ)/scale)+ENNReal.ofReal ((units i:ℝ)/100000) ≤ 1
  by_cases pos : 0 ≤ (ceilingAt 0 cells i:ℝ)
  · rw [← ENNReal.ofReal_add (div_nonneg pos (by norm_num [scale])) (by positivity)]
    apply ENNReal.ofReal_le_one.mpr
    unfold scale at cap ⊢
    push_cast at cap ⊢
    linarith only [cap]
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) (by norm_num [scale])),zero_add]
    apply ENNReal.ofReal_le_one.mpr
    exact (div_le_one (by norm_num)).mpr (by exact_mod_cast tot)

end
end DistinctCycleLengths.V2K14.Ledger.Short
