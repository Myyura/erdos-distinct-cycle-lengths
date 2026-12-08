module
public import DistinctCycleLengths.V2LogInterval

/-! The five finite generators of the two-state price. The twelve rationals
are parameters.json, SHA256 4bf650cc3e56f1cf21e8c7912b80239e2e3e7f42ae1e51fceecc2a7e8a5840a2.
The logarithm witnesses are certified in rational arithmetic by V2LogInterval. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Real Finset
open scoped Classical

def probability : ℚ := 2867321897/40000000000
def tiltRate : ℚ := 5785834171/1000000000000
def statePair (s : Bool) (i : Fin 5) : ℚ × ℚ :=
  let f : ℚ := 5061649791/15625000000
  let h : ℚ := 503400254707/500000000000
  let g : ℚ := 190053413871/1000000000000
  let k : ℚ := 347504478103/500000000000
  let df : ℚ := 7768748131/1000000000000
  let dh : ℚ := -59996465661/1000000000000
  let dg : ℚ := 24706893713/1000000000000
  let dk : ℚ := 36328637493/1000000000000
  let eq : ℚ := -137706959107/1000000000000
  let es : ℚ := -19445657737/125000000000
  let t := if s then 2*(1-probability) else -2*probability
  let w := ![(1/4:ℚ), f, 1/2-f, g, 1/4-g] i
  let b := ![(5/6:ℚ), h, 2-4*h/3, k, 4/3-3*k/2] i
  let dw := ![(0:ℚ),df,-df,dg,-dg] i
  let db := ![(0:ℚ),dh,eq,dk,es] i
  (w+dw*t,b+db*t)

def generator (s : Bool) (i : Fin 5) : Label := ⟨(statePair s i).1,(statePair s i).2⟩

/-- Conservative rational lower bounds on the tilted intercept deficits. -/
def gain (i : Fin 5) : ℚ := ![(111833:ℚ),12735,8736,75869,51971] i / 1000000

def shift (s : Bool) (i : Fin 5) : ℕ :=
  if s then ![2,2,3,3,7] i else ![2,2,3,3,4] i

private def lowerLog (s : Bool) (i : Fin 5) : ℚ := logLower (statePair s i).1 (shift s i) 10
private def upperLog (s : Bool) (i : Fin 5) : ℚ := logUpper (statePair s i).1 (shift s i) 10
private def witness (s : Bool) (i : Fin 5) : ℚ :=
  8/3-1557/2000-1123138087/1000000000*upperLog s i-(statePair s i).2/(statePair s i).1-
    tiltRate*(upperLog s i-(probability*lowerLog true i+(1-probability)*lowerLog false i))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
private theorem checks (s : Bool) (i : Fin 5) :
    0 < (statePair s i).1 ∧ (statePair s i).1 ≤ 1/2 ∧ 1 ≤ 2^(shift s i)*(statePair s i).1 ∧
    upperLog s i ≤ 0 ∧ 0 < gain i ∧ gain i ≤ witness s i := by
  cases s <;> fin_cases i <;> decide +kernel

private theorem a_lower : (1123138087/1000000000 : ℝ) ≤ temperature := by
  have h := (unitLog_bounds 2 (by norm_num) 10).2
  apply (le_div_iff₀ (log_pos (by norm_num : 1 < (2:ℝ)))).mpr
  have exactBound : (unitLogUpper 2 10 : ℝ)*(1123138087/1000000000) ≤ beta := by
    unfold beta
    have t : unitLogUpper 2 10*((1123138087:ℚ)/1000000000) ≤ (1557:ℚ)/2000 := by decide +kernel
    have t' := (Rat.cast_le (K := ℝ)).mpr t
    push_cast at t'
    exact t'
  calc
    1123138087/1000000000*log 2 ≤ 1123138087/1000000000*(unitLogUpper 2 10 : ℝ) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ beta := by linarith only [exactBound]

theorem generator_checks (i : Fin 5) :
    (∀ s, 0 < (generator s i).weight ∧ (generator s i).weight ≤ 1/2) ∧ (0:ℝ) < gain i ∧
    Tilted probability tiltRate (gain i) (generator true i) (generator false i) := by
  have b (s) := log_bounds (checks s i).1 (checks s i).2.2.1 10
  have pr : 0 ≤ (probability : ℝ) := by norm_num [probability]
  have pr' : 0 ≤ 1-(probability : ℝ) := by norm_num [probability]
  have ls : 0 ≤ (tiltRate : ℝ) := by norm_num [tiltRate]
  have left (s) : (↑(lowerLog s i) : ℝ) ≤ log (generator s i).weight := (b s).1
  have right (s) : log (generator s i).weight ≤ (upperLog s i : ℝ) := (b s).2
  have meanLe := add_le_add (mul_le_mul_of_nonneg_left (left true) pr)
    (mul_le_mul_of_nonneg_left (left false) pr')
  have each (s) : (↑(gain i):ℝ)+tiltRate*(log (generator s i).weight-
      (probability*log (generator true i).weight+(1-(probability:ℝ))*log (generator false i).weight)) ≤
      deficit temperature (generator s i) := by
    have wpos : 0 < (generator s i).weight := by change 0 < ((statePair s i).1:ℝ); exact_mod_cast (checks s i).1
    have neg : (↑(upperLog s i):ℝ) ≤ 0 := by exact_mod_cast (checks s i).2.2.2.1
    have control := mul_le_mul_of_nonneg_left (sub_le_sub (right s) meanLe) ls
    have mulLog := (mul_le_mul_of_nonneg_left (right s) temperature_pos.le).trans
      (mul_le_mul_of_nonpos_right a_lower neg)
    have calcBound : (↑(gain i):ℝ) ≤ ↑(witness s i) := by exact_mod_cast (checks s i).2.2.2.2.2
    simp only [witness,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_one,
      Rat.cast_ofNat] at calcBound
    rw [deficit_eq wpos]
    have hbeta : temperature*log 2 = 1557/2000 := div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'
    rw [hbeta]
    change _ ≤ 8/3-1557/2000-temperature*log (generator s i).weight-
      ((statePair s i).2:ℝ)/(statePair s i).1
    linarith only [calcBound,mulLog,control]
  exact ⟨fun s => ⟨by change 0 < ((statePair s i).1:ℝ); exact_mod_cast (checks s i).1,
      by change ((statePair s i).1:ℝ) ≤ 1/2
         have h := (Rat.cast_le (K := ℝ)).mpr (checks s i).2.1
         push_cast at h
         exact h⟩,
    by exact_mod_cast (checks true i).2.2.2.2.1,each true,each false⟩

end DistinctCycleLengths.V2.TwoState
