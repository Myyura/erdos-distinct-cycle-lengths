module

public import DistinctCycleLengths.CutoffCapacity
public import DistinctCycleLengths.CutoffLaplace
public import DistinctCycleLengths.CutoffTime

/-! Finite-clock construction of the cutoff family with the error constant
of Lemma 3.2. All cost and rank estimates refer to the actual output laws. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily
open scoped Classical BigOperators
noncomputable section

theorem cutoff_law {m n k : ℕ} (G : Edges m n) (hn : 0<n) (hk : 4 ≤ k)
    (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ] (pos : ∀ᵐ w ∂μ, ∀ e, 0<w e)
    (ci : Integrable (lengthOn univ) μ) (cap : ∑ C ∈ cycles G, μ.map (lengthOn C) ≤ volume)
    {γ : ℝ} (rank : ((m+1-n:ℕ):ℝ)*μ.real Set.univ = γ)
    (cost : ∫ w, lengthOn univ w ∂μ = γ) :
    ∃ F : MetricFamily (Small G k), F.Admissible ∧ F.cycleMeasure ≤ volume ∧
      (∀ p, isCyclicBlock (F.graph p) = true) ∧ (∀ p, (cycles (F.graph p)).card ≤ k^2) ∧
      γ-(2*γ+8*Real.log k+4)/(k:ℝ) ≤ 2*F.integratedRank-F.integratedCost := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  let dt : ℝ := 1/(k:ℝ)^2
  let T := k^2
  have dp : 0 < dt := by dsimp [dt]; positivity
  have endtime : (T:ℝ)*dt = 1 := by dsimp [T,dt]; push_cast; field_simp
  let F := output (k:=k) G hn dt T μ
  refine ⟨F,output_admissible G hn dt T μ pos ci dp.le,
    (output_cycleMeasure G hn dt T μ dp.le pos).trans cap, (fun p => BlockSplit.encoded_block G p.val.property.2.1 p.val.property.2.2), output_count G hn dt T μ,?_⟩
  let A (i : ℕ) := ∫ w, costProxy G k w dt i ∂μ
  let J (t : ℕ) := γ-2*dt*∑ i ∈ range t, A i
  have low := time_budget hk J A γ (by simp [J]) (fun t _ => by
    dsimp [J,dt]; rw [sum_range_succ]; ring_nf; exact le_rfl)
    (fun t ht => by simpa [A,costProxy,ht,lengthOn] using cost.le) (fun t ht _ => by
      have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
      have surv := laplace_bound G μ pos (mul_pos tp dp) cap
      dsimp [A]
      simp only [costProxy,not_lt.mpr ht,ite_false,integral_const_mul]
      calc
        _ ≤ 3/(k:ℝ)*(1/(t*dt)) := mul_le_mul_of_nonneg_left surv (by positivity)
        _ = _ := by dsimp [dt]; field_simp)
  have last := laplace_bound G μ pos (u:=1) zero_lt_one cap
  have fac := mul_le_mul_of_nonneg_left last (by positivity : 0 ≤ 3/(k:ℝ))
  have ip (i) := proxy_integrable G μ pos k i dp.le ci
  have isurv := surviving_integrable G μ pos (u:=1) zero_le_one
  let r : ℝ := (m+1-n : ℕ)
  let net (w : Fin m → ℝ) := 2*r-lengthOn univ w-2*dt*(∑ i ∈ range T, costProxy G k w dt i)-
    3/(k:ℝ)*survivingSum G w 1
  have netInt : Integrable net μ :=
    (((integrable_const _).sub ci).sub ((integrable_finsetSum _ (fun i _ => ip i)).const_mul _)).sub (isurv.const_mul _)
  have billInt := integrable_finsetSum univ (fun p _ => weighted_profit_integrable (k:=k) G hn dt T μ pos ci dp.le p)
  have comparison : (∫ w, net w ∂μ) ≤ ∫ w, ∑ p, rowWeight G k hn dt T w p*profit G w p ∂μ := by
    apply integral_mono_ae netInt billInt
    filter_upwards [pos] with w hw
    simpa only [net,r,lengthOn,endtime] using sample_bound G k w hn (by omega) (fun e => (hw e).le) dp.le T
  have val : ∫ w, net w ∂μ = J T - 3/(k:ℝ)* ∫ w, survivingSum G w 1 ∂μ := by
    let start (w : Fin m → ℝ) := 2*r - lengthOn univ w
    let paid (w : Fin m → ℝ) := 2*dt*∑ i ∈ range T, costProxy G k w dt i
    let rest (w : Fin m → ℝ) := 3/(k:ℝ)*survivingSum G w 1
    have iStart : Integrable start μ := (integrable_const _).sub ci
    have iPaid : Integrable paid μ := (integrable_finsetSum _ (fun i _ => ip i)).const_mul _
    have iRest : Integrable rest μ := isurv.const_mul _
    have iDiff : Integrable (fun w => start w-paid w) μ := iStart.sub iPaid
    change (∫ w, (start w-paid w)-rest w ∂μ) = _
    rw [integral_sub iDiff iRest,integral_sub iStart iPaid]
    dsimp only [start,paid,rest]
    rw [integral_sub (integrable_const (2*r)) ci,integral_const,integral_const_mul,integral_const_mul,
      integral_finsetSum _ (fun i _ => ip i),cost]
    change μ.real Set.univ*(2*r)-γ-2*dt*(∑ i ∈ range T,A i)-_ = _
    change r*μ.real Set.univ = γ at rank
    dsimp [J]; linarith only [rank]
  rw [val] at comparison
  rw [output_profit G hn dt T μ pos ci dp.le]
  apply le_trans _ comparison
  change γ - (2*γ+8*Real.log k)/(k:ℝ) ≤ J T at low
  calc
    _ ≤ (γ-(2*γ+8*Real.log k)/(k:ℝ)) - 3/(k:ℝ)*(1/1) := by field_simp; linarith
    _ ≤ _ := sub_le_sub low fac

end
end DistinctCycleLengths.Mesh.Cutoff
