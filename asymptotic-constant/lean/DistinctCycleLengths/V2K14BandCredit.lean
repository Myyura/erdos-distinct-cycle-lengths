module
public import DistinctCycleLengths.V2CompletionPrimitive
public import DistinctCycleLengths.V2K14TetraReservoir
public import DistinctCycleLengths.V2K14RoleLookup

/-! The integration rule in the moving ledger, applied directly to the
verified marginal of a prescribed cycle. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open MeasureTheory Set V2Completion Finset MetricFamily
open scoped ENNReal Classical

def meshUnit : ℚ := 33323/16000000

def primitiveAt (k : ℕ) : ℚ :=
  let t := meshUnit*k
  let j := ⌊3*t/2⌋₊-1
  let z := t-2*((j:ℚ)+1)/3
  22/9+(-4/3+4*z/3-z^2/2)/2^j

def fee (a b : ℕ) : ℚ := (primitiveAt b-primitiveAt a)/(meshUnit*((b:ℚ)-a))

private theorem cast_tick : (meshUnit : ℝ) = tick := by norm_num [meshUnit,tick]

theorem primitiveAt_real (k : ℕ) : (primitiveAt k:ℝ) = completionPrimitive (tick*k) := by
  let t : ℚ := meshUnit*k
  have nn : (0:ℚ) ≤ 3*t/2 := by dsimp [t,meshUnit]; positivity
  have cast : ((3*t/2:ℚ):ℝ) = 3*(tick*k)/2 := by simp [t,cast_tick]
  have fl : ⌊3*(tick*k)/2⌋₊ = ⌊3*t/2⌋₊ := by
    rw [←cast]
    apply (Nat.floor_eq_iff (show 0 ≤ ((3*t/2:ℚ):ℝ) by exact_mod_cast nn)).mpr
    constructor
    · exact_mod_cast Nat.floor_le nn
    · exact_mod_cast Nat.lt_floor_add_one (3*t/2)
  unfold primitiveAt completionPrimitive binPrimitive knot stationCount
  rw [fl]
  push_cast
  rw [cast_tick]

theorem marginal_fee (w : ℚ) (a b : ℕ) (hw : 0 ≤ w) (hab : a < b) :
    (∫ x, completionValue x ∂Mixture.band w a b) = (w*fee a b : ℚ) := by
  have wt : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  have tr : 0 < tick := by norm_num [tick]
  have ordered : tick*(a:ℝ) < tick*b := mul_lt_mul_of_pos_left (by exact_mod_cast hab) tr
  unfold Mixture.band V2Affine.intervalLaw
  push_cast
  rw [min_eq_left ordered.le,max_eq_right ordered.le,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal wt,ENNReal.toReal_ofReal (abs_nonneg _),restrict_Ioo_eq_restrict_Ioc,
    ←intervalIntegral.integral_of_le ordered.le,completion_integral _ _ ordered.le]
  simp only [smul_eq_mul,abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ordered.le)),fee,
    Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,primitiveAt_real,cast_tick,mul_sub]
  ring

def tetraNet (r : Tetra.Row) : ℚ :=
  r.mass*(6-∑ k : Fin 7, fee r.lo[k] r.hi[k])-meshUnit*r.prescribedCost

def checkTetra (r : Tetra.Row) : Bool :=
  decide (0 ≤ r.mass ∧ ∀ k : Fin 7, r.lo[k] < r.hi[k]) &&
    ((reference r.sourceIndex).map Totals.profit == some ⌊(10:ℚ)^23*tetraNet r⌋)

private theorem tetraChecks : Tetra.rows.all checkTetra := by decide +kernel

/-- An exact statement about the row as entered in the final 3,150-row ledger:
its profit entry is rounded down from the genuine metric marginal integrals. -/
theorem tetra_credit (i : Fin Tetra.rows.length) :
    let r := Tetra.rows[i]
    ∃ s, rows[r.sourceIndex]? = some s ∧
      (s.profit:ℝ)/10^23 ≤ (r.mass:ℝ)*6-tick*(r.prescribedCost:ℝ)-
        ∑ k : Fin 7, ∫ t, completionValue t ∂(r.law.map (lengthOn (Tetra.cycleAt k))) := by
  let r := Tetra.rows[i]
  have ok : checkTetra r := List.all_eq_true.mp tetraChecks r (List.getElem_mem ..)
  simp only [checkTetra,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  rw [reference_eq] at ok
  cases hx : rows[r.sourceIndex]? with
  | none => simp [hx] at ok
  | some s =>
    refine ⟨s,hx,?_⟩
    have rounded : s.profit = ⌊(10:ℚ)^23*tetraNet r⌋ := by simpa [hx] using ok.2
    have hfloor := Int.floor_le ((10:ℚ)^23*tetraNet r)
    rw [←rounded] at hfloor
    have lb : (s.profit:ℝ)/10^23 ≤ (tetraNet r:ℝ) := by
      have real : (s.profit:ℝ) ≤ 10^23*(tetraNet r:ℝ) := by exact_mod_cast hfloor
      linarith
    apply lb.trans_eq
    have each (k : Fin 7) :
        (∫ t, completionValue t ∂(r.law.map (lengthOn (Tetra.cycleAt k)))) = (r.mass*fee r.lo[k] r.hi[k]:ℚ) := by
      rw [show r.law.map (lengthOn (Tetra.cycleAt k)) = _ from Tetra.packing_marginals i k]
      exact marginal_fee _ _ _ ok.1.1 (ok.1.2 k)
    change (tetraNet r:ℝ) = (r.mass:ℝ)*6-tick*(r.prescribedCost:ℝ)-
      ∑ k : Fin 7, ∫ t, completionValue t ∂(r.law.map (lengthOn (Tetra.cycleAt k)))
    rw [sum_congr rfl (fun k _ => each k)]
    simp only [tetraNet,Rat.cast_mul,Rat.cast_sub,Rat.cast_sum,Rat.cast_ofNat,cast_tick]
    rw [←Finset.mul_sum]
    ring

end DistinctCycleLengths.V2K14.Ledger
