module
public import DistinctCycleLengths.PrescribedMesh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Growth estimates for the prescribed denominator and for its
logarithmic schedule as the requested integer order tends to infinity. -/
@[expose] public section
namespace DistinctCycleLengths.RateOrders
open Filter
open scoped Topology

private theorem log_small {a : ℝ} (ap : 0<a) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ a*x := by
  have lim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one,one_mul,add_zero] at lim
  filter_upwards [lim.eventually_lt_const ap,eventually_gt_atTop (0:ℝ)] with x h pos
  exact ((div_lt_iff₀ pos).mp h).le

theorem scale_sublinear {L a : ℝ} (lp : 0<L) (ap : 0<a) :
    ∀ᶠ n : ℕ in atTop, (prescribedMeshIndex L n : ℝ) ≤ a*Real.log n := by
  have atX := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have sm := atX.eventually (log_small (sq_pos_of_pos (div_pos ap lp)))
  filter_upwards [sm,atX.eventually_ge_atTop 1] with n small high
  let x := Real.log n
  have x1 : 1≤x := high
  have xp := zero_le_one.trans x1
  have root : Paper.logScale n ≤ (a/L)*x := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg (div_nonneg ap.le lp.le) xp,?_⟩
    have h := mul_le_mul_of_nonneg_left small xp
    change x*Real.log x ≤ x*((a/L)^2*x) at h
    nlinarith only [h]
  have fl := Nat.floor_le (mul_nonneg lp.le (Real.sqrt_nonneg _)) (a := L*Paper.logScale n)
  change (⌊L*Paper.logScale n⌋₊:ℝ) ≤ _
  apply fl.trans
  calc
    L*Paper.logScale n ≤ L*((a/L)*x) := mul_le_mul_of_nonneg_left root lp.le
    _ = _ := by change _ = a*x; field_simp

theorem scale_sizes {L : ℝ} (hL : 2≤L) : ∀ᶠ n : ℕ in atTop,
    1≤Real.log n ∧ 1≤Real.log (prescribedMeshIndex L n) ∧
    (prescribedMeshIndex L n:ℝ)^2 ≤ 2*L^2*Real.log n*Real.log (prescribedMeshIndex L n) := by
  have lp : 0<L := by linarith
  have atX := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have atY := Real.tendsto_log_atTop.comp atX
  have atK := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (prescribedIndex_atTop lp))
  filter_upwards [atX.eventually_ge_atTop 1,atY.eventually_ge_atTop 1,atK.eventually_ge_atTop 1] with n x1 y1 k1
  let x := Real.log n
  let k := prescribedMeshIndex L n
  change 1≤x at x1
  have xp : 0≤x := zero_le_one.trans x1
  have y : 1≤Real.log x := y1
  have d2 : (Paper.logScale n)^2 = x*Real.log x := Real.sq_sqrt (mul_nonneg xp (zero_le_one.trans y))
  have dlo : Real.sqrt x ≤ Paper.logScale n := Real.sqrt_le_sqrt (le_mul_of_one_le_right xp y)
  have s1 := Real.one_le_sqrt.mpr x1
  have low : Real.sqrt x ≤ (k:ℝ) := by
    have f := Nat.lt_floor_add_one (L*Paper.logScale n)
    change L*Paper.logScale n < (k:ℝ)+1 at f
    have pay : 2*Paper.logScale n ≤ L*Paper.logScale n := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)
    linarith only [f,dlo,s1,pay]
  have log := Real.log_le_log (Real.sqrt_pos.mpr (zero_lt_one.trans_le x1)) low
  rw [Real.log_sqrt xp] at log
  have hi : (k:ℝ) ≤ L*Paper.logScale n := Nat.floor_le (mul_nonneg lp.le (Real.sqrt_nonneg _))
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg k) hi 2
  rw [mul_pow,d2] at sq
  refine ⟨x1,k1,sq.trans ?_⟩
  change _ ≤ 2*L^2*x*Real.log k
  nlinarith only [mul_le_mul_of_nonneg_left log (mul_nonneg (sq_nonneg L) xp)]

theorem log_stage_bound (D : ℝ) (dp : 0<D) :
    ∀ᶠ k : ℕ in atTop, D*(Real.log k+2)*2 ≤ Real.sqrt k := by
  let a := 1/(8*D)
  have ap : 0<a := by dsimp [a]; positivity
  have root := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [root.eventually (log_small ap),root.eventually_ge_atTop (8*D)] with k sm big
  change Real.log (Real.sqrt k) ≤ a*Real.sqrt k at sm
  change 8*D≤Real.sqrt k at big
  rw [Real.log_sqrt (Nat.cast_nonneg k)] at sm
  have eq : D*a=1/8 := by dsimp [a]; field_simp
  have prod := mul_le_mul_of_nonneg_left sm dp.le
  nlinarith only [prod,big,congrArg (fun r : ℝ => r*Real.sqrt k) eq]

theorem polynomial_negligible {L : ℝ} (lp : 0<L) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, (prescribedMeshIndex L n:ℝ)^p ≤ Real.exp (Real.log n/48) := by
  have atX := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have pos := (prescribedIndex_atTop lp).eventually_ge_atTop 1
  have pp : (0:ℝ) < (p:ℝ)+1 := by positivity
  have bound := atX.eventually (log_small (a:=1/(48*((p:ℝ)+1))) (by positivity))
  filter_upwards [bound,pos,scale_sublinear (a:=1) lp zero_lt_one,atX.eventually_ge_atTop 1] with n small kp sub x1
  let k := prescribedMeshIndex L n
  let x := Real.log n
  change 1≤x at x1
  change Real.log x ≤ 1/(48*((p:ℝ)+1))*x at small
  have kp' : (0:ℝ)<k := by exact_mod_cast kp
  have log := Real.log_le_log kp' (by simpa using sub : (k:ℝ)≤x)
  have xx : 48*((p:ℝ)+1)*Real.log x ≤ x := by
    rw [one_div_mul_eq_div] at small
    exact (by nlinarith only [(le_div_iff₀ (by positivity : (0:ℝ)<48*((p:ℝ)+1))).mp small])
  rw [← Real.exp_log (pow_pos kp' p),Real.log_pow]
  apply Real.exp_le_exp.mpr
  change _ ≤ x/48
  nlinarith only [mul_le_mul_of_nonneg_left log (Nat.cast_nonneg p),xx,Real.log_nonneg x1]

end DistinctCycleLengths.RateOrders
