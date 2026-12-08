module
public import DistinctCycleLengths.V2K14BandCredit
public import DistinctCycleLengths.V2K14Six

/-! The rounded profit of each six-edge affine row is bounded by its
actual graph profit after paying for all seven occupied cycle bands. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open Finset MeasureTheory Set MetricFamily V2Completion
open scoped ENNReal Classical

def sixFee (r : SixRow) (s : Finset (Fin 6)) : ℚ :=
  let a := endpoint r.start s
  let b := endpoint r.finish s
  fee (min a b) (max a b)

def sixWeight (r : SixRow) : ℚ := r.mass/(Q:ℚ)
def sixNet (r : SixRow) : ℚ := 6*sixWeight r-meshUnit*r.costNum/(2*Q)-
  (cycles.map (fun s => sixWeight r*sixFee r s)).sum

def checkSix (r : SixRow) : Bool :=
  (reference r.sourceIndex).map Totals.profit == some ⌊(10:ℚ)^23*sixNet r⌋

private theorem six_marginal (r : SixRow) (valid : r.valid) {s} (hs : s ∈ cycles) :
    (∫ t, completionValue t ∂r.law.map (lengthOn s)) = (sixWeight r*sixFee r s : ℚ) := by
  simp only [SixRow.valid,Bool.and_eq_true] at valid
  have ne : endpoint r.start s ≠ endpoint r.finish s := by
    simpa using List.all_eq_true.mp valid.2 s hs
  have dne : lengthOn s (ends r.start) ≠ lengthOn s (ends r.finish) := by
    simpa only [length_ends,ne_eq,mul_right_inj' (by norm_num [tick] : tick≠0),Nat.cast_inj] using ne
  rw [SixRow.law,V2Affine.cycle_marginal _ _ _ _ dne,length_ends,length_ends]
  have weight_eq : r.weight = (sixWeight r:ℝ) := by simp [sixWeight,SixRow.weight]
  rw [weight_eq]
  have pos : 0 ≤ sixWeight r := by unfold sixWeight; positivity
  rcases lt_or_gt_of_ne ne with lt|gt
  · simpa only [sixFee,min_eq_left lt.le,max_eq_right lt.le,Mixture.band,Rat.cast_natCast] using
      marginal_fee (sixWeight r) _ _ pos lt
  · rw [Mixture.swap]
    simpa only [sixFee,min_eq_right gt.le,max_eq_left gt.le,Mixture.band,Rat.cast_natCast] using
      marginal_fee (sixWeight r) _ _ pos gt

private theorem six_profit (r : SixRow) (valid : r.valid) :
    (sixNet r:ℝ) = 6*r.law.real univ - (∫ x, lengthOn univ x ∂r.law) -
      ∑ s ∈ Mesh.cycles graph, ∫ t, completionValue t ∂r.law.map (lengthOn s) := by
  have rank := row_rank r
  have profit : 6*r.law.real univ = (6:ℝ)*(sixWeight r:ℝ) := by
    simp only [sixWeight,Rat.cast_div,Rat.cast_natCast] at *
    push_cast at rank
    rw [mul_div_assoc] at rank
    linarith
  rw [profit,row_cost,graph_cycles,List.sum_toFinset _ cycles_nodup]
  have sums : (cycles.map (fun s => ∫ t, completionValue t ∂r.law.map (lengthOn s))).sum =
      (cycles.map (fun s => ((sixWeight r*sixFee r s:ℚ):ℝ))).sum :=
    congrArg List.sum (List.map_congr_left (fun s hs => six_marginal r valid hs))
  rw [sums]
  simp only [sixNet,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_sub,Rat.cast_ofNat,
    Rat.cast_list_sum,List.map_map,Function.comp_def,show (meshUnit:ℝ) = tick by norm_num [meshUnit,tick]]

private theorem credit00 : rows00.all checkSix := by decide +kernel
private theorem credit01 : rows01.all checkSix := by decide +kernel
private theorem credit02 : rows02.all checkSix := by decide +kernel
private theorem credit03 : rows03.all checkSix := by decide +kernel
private theorem credit04 : rows04.all checkSix := by decide +kernel
private theorem credit05 : rows05.all checkSix := by decide +kernel
private theorem credit06 : rows06.all checkSix := by decide +kernel
private theorem credit07 : rows07.all checkSix := by decide +kernel
private theorem credit08 : rows08.all checkSix := by decide +kernel
private theorem credit09 : rows09.all checkSix := by decide +kernel
private theorem credit10 : rows10.all checkSix := by decide +kernel
private theorem credit11 : rows11.all checkSix := by decide +kernel
private theorem credit12 : rows12.all checkSix := by decide +kernel
private theorem credit13 : rows13.all checkSix := by decide +kernel
private theorem credit14 : rows14.all checkSix := by decide +kernel
private theorem credit15 : rows15.all checkSix := by decide +kernel
private theorem credit16 : rows16.all checkSix := by decide +kernel
private theorem credit17 : rows17.all checkSix := by decide +kernel
private theorem credit18 : rows18.all checkSix := by decide +kernel
private theorem credit19 : rows19.all checkSix := by decide +kernel

private theorem six_checks : V2K14.rows.all checkSix := by
  simp [V2K14.rows,group0,group1,group2,group3,credit00,credit01,credit02,credit03,credit04,credit05,credit06,credit07,credit08,credit09,credit10,credit11,credit12,credit13,credit14,credit15,credit16,credit17,credit18,credit19]

theorem six_credit (r : SixRow) (member : r ∈ V2K14.rows) :
    ∃ entry, rows[r.sourceIndex]? = some entry ∧ (entry.profit:ℝ)/10^23 ≤
      6*r.law.real univ - (∫ x, lengthOn univ x ∂r.law) -
      ∑ s ∈ Mesh.cycles graph, ∫ t, completionValue t ∂r.law.map (lengthOn s) := by
  have chk : checkSix r := List.all_eq_true.mp six_checks r member
  simp only [checkSix,beq_iff_eq,reference_eq] at chk
  cases h : rows[r.sourceIndex]? with
  | none => simp [h] at chk
  | some entry =>
    refine ⟨entry,rfl,?_⟩
    have eqn : entry.profit = ⌊(10:ℚ)^23*sixNet r⌋ := by simpa [h] using chk
    have bound := Int.floor_le ((10:ℚ)^23*sixNet r)
    rw [←eqn] at bound
    have real : (entry.profit:ℝ) ≤ 10^23*(sixNet r:ℝ) := by exact_mod_cast bound
    rw [←six_profit r (row_valid r member)]
    linarith

end DistinctCycleLengths.V2K14.Ledger
