module

public import DistinctCycleLengths.CutoffClockSchedule
public import DistinctCycleLengths.CutoffDyadic

/-! Cost-sensitive metric cutoff of Lemma 4.7 from the balanced edge cut
of Lemma 4.3. The states, edge restrictions, laws, capacity inequality and
error constant are constructed here. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] (F : MetricFamily I) (adm : F.Admissible)
  (cap : F.cycleMeasure ≤ volume) {c : ℝ} (rules : ∀ i,BalancedRule (F.graph i) c)

include adm cap rules

theorem cost_sensitive_schedule (cn : 0≤c) {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (ep : 0<η) :
    ∃ D : StageSchedule, let H := assembleFamily (byType F adm rules k D.threshold D.duration D.nonnegative D.steps)
      H.Admissible ∧ H.cycleMeasure ≤ F.cycleMeasure ∧ (∀ p,isCyclicBlock (H.graph p)=true) ∧
      (∀ p,(cycles (H.graph p)).card ≤ k^2) ∧ H.integratedRank ≤ F.integratedRank ∧ H.integratedCost ≤ F.integratedCost ∧
      2*F.integratedRank-F.integratedCost - (8*c+58)*F.integratedCost^((1:ℝ)/4)/k - η ≤
        2*H.integratedRank-H.integratedCost := by
  let K : ℝ := k
  have kp : 0<K := by dsimp [K]; exact_mod_cast (show 0<k by omega)
  let u := F.integratedCost
  have up : 0≤u := sum_nonneg fun i _ => integral_nonneg_of_ae ((adm i).2.2.1.mono fun w hw => sum_nonneg fun e _ => (hw e).le)
  let a := Real.sqrt (Real.sqrt u)
  have ap : 0≤a := Real.sqrt_nonneg _
  have a4 : a^4=u := by
    have sq : a^2=Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt up,congrArg (fun x : ℝ => x^2) sq]
  have quarter : u^((1:ℝ)/4) = a := by
    dsimp [a]; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul up]
    congr 1; norm_num
  let C := 8*c+58
  have cp : 0<C := by dsimp [C]; linarith
  let s := a+(η*K/(2*C))
  have sp : 0<s := add_pos_of_nonneg_of_pos ap (by positivity)
  have ua : u≤s^4 := a4 ▸ pow_le_pow_left₀ ap (show a≤s from le_add_of_nonneg_right (by positivity)) 4
  have tune : C*s/K=C*a/K+η/2 := by dsimp [s]; field_simp
  let dt := duration K s
  let T := threshold K s
  have dp (i) : 0≤dt i := (duration_pos kp sp i).le
  have tp (i) : 0<T i := threshold_pos kp sp i
  obtain ⟨j,terminal⟩ := terminal_epoch kp sp (half_pos ep)
  let H := assembleFamily (byType F adm rules k T dt dp (j+1))
  obtain ⟨admH,capH,blocks,count,rank,cost,base⟩ := assembly_bounds F adm rules k T dt dp cn hk tp (j+1)
  refine ⟨⟨T,dt,tp,dp,j+1⟩,admH,capH,blocks,count,rank,cost,?_⟩
  let net := 2*F.integratedRank-F.integratedCost
  let A := allCharges (c:=c) F k T dt
  let J (t : ℕ) := net-∑ l ∈ range t,A l
  have first : A 0 = 2*dt 0*u := by
    simp only [A,allCharges,stageCharge,ite_true,integral_const_mul,u,integratedCost,lengthOn]
    rw [mul_sum]
  have later (l : ℕ) : A (l+1) ≤ (4*c/(T (l+1))^2 + 4*(dt (l+1))*(T (l+1))/K^2)*(1/epoch K s l) := by
    have time := epoch_sum K s l
    have lpos : 0<epoch K s l := by dsimp [epoch]; positivity
    have bound := family_laplace F adm cap lpos
    have mult := mul_le_mul_of_nonneg_left bound (show 0≤4*c/(T (l+1))^2 + 4*(dt (l+1))*(T (l+1))/K^2 by
      have h := tp (l+1); have hh := dp (l+1); positivity)
    dsimp only [A,allCharges]
    simp only [stageCharge,Nat.succ_ne_zero,ite_false,integral_const_mul,← mul_sum]
    change _ * (∑ i,∫ w,survivingSum (F.graph i) w (∑ a ∈ range (l+1),dt a) ∂F.law i) ≤ _
    rw [time]; exact mult
  have start : J 0 - 2*duration K s 0*s^4 ≤ J 1 := by
    simp only [J,sum_range_zero,sub_zero,sum_range_one,first]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left ua (mul_nonneg (by norm_num) (dp 0))) _
  have step (l) : J (l+1)-(4*c/(T (l+1))^2+4*dt (l+1)*T (l+1)/K^2)*(1/epoch K s l) ≤ J (l+2) := by
    have z := later l
    dsimp only [J]
    rw [sum_range_succ _ (l+1)]; linarith
  have low := dyadic_budget kp sp cn J start step j
  change J (j+1)-3/K*allSurvival F (∑ l ∈ range (j+1),dt l) ≤ 2*H.integratedRank-H.integratedCost at base
  rw [epoch_sum] at base
  apply le_trans _ base
  have lpos : 0<epoch K s j := by dsimp [epoch]; positivity
  have z := mul_le_mul_of_nonneg_left (family_laplace F adm cap lpos) (show 0≤3/K by positivity)
  change 3/K*allSurvival F (epoch K s j) ≤ _ at z
  have j0 : J 0=net := by simp [J]
  rw [j0] at low
  change net-C*u^((1:ℝ)/4)/K-η ≤ _
  rw [quarter]
  change net-C*s/K ≤ J (j+1) at low
  rw [tune] at low
  linarith only [low,z,terminal]

theorem cost_sensitive_cutoff (cn : 0≤c) {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (ep : 0<η) :
    ∃ H : MetricFamily ((i:I) × Small (F.graph i) k),
      H.Admissible ∧ H.cycleMeasure ≤ F.cycleMeasure ∧ (∀ p,isCyclicBlock (H.graph p)=true) ∧
      (∀ p,(cycles (H.graph p)).card ≤ k^2) ∧ H.integratedRank ≤ F.integratedRank ∧ H.integratedCost ≤ F.integratedCost ∧
      2*F.integratedRank-F.integratedCost - (8*c+58)*F.integratedCost^((1:ℝ)/4)/k - η ≤
        2*H.integratedRank-H.integratedCost := by
  obtain ⟨D,h⟩ := cost_sensitive_schedule F adm cap rules cn hk ep
  exact ⟨_,h⟩

end
end DistinctCycleLengths.Mesh.Cutoff
