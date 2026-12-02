module

public import DistinctCycleLengths.CutoffFinalSample
public import DistinctCycleLengths.CutoffLaplace

/-! Integrating the adaptive cutoff over arbitrary finite input laws. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily Subdivision Poisson
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) {c : ℝ} (rule : BalancedRule G c) (k : ℕ)
    (T dt : ℕ → ℝ) (hn : 0<n) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (pos : ∀ᵐ w ∂μ, ∀ e, 0<w e) (ci : Integrable (lengthOn univ) μ)

include pos ci

theorem charged_integrable (dp : ∀ i, 0≤dt i) (i) : Integrable (fun w => stageCharge (c:=c) G k T dt w i) μ := by
  unfold stageCharge
  split
  · exact ci.const_mul _
  · exact (surviving_integrable G μ pos (sum_nonneg fun j _ => dp j)).const_mul _

theorem integrated_stage (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : ∀ i,0<T i) (dp : ∀ i,0≤dt i) (i) :
    let F := Outcome.output G (stageOutcome G rule k T dt hn dp i) μ
    2*(((m+1-n:ℕ):ℝ)*μ.real Set.univ)-(∫ w,lengthOn univ w ∂μ)-
      (∑ j ∈ range i, ∫ w, stageCharge (c:=c) G k T dt w j ∂μ)-
      (3/(k:ℝ))*(∫ w,survivingSum G w (∑ j ∈ range i,dt j) ∂μ) ≤ 2*F.integratedRank-F.integratedCost := by
  let r : ℝ := (m+1-n : ℕ)
  let R := stageOutcome G rule k T dt hn dp i
  have charged (j) := charged_integrable (c:=c) G k T dt μ pos ci dp j
  have surv := surviving_integrable G μ pos (sum_nonneg (s:=range i) fun j _ => dp j)
  let start (w : Fin m → ℝ) := 2*r-lengthOn univ w
  let fees (w : Fin m → ℝ) := ∑ j ∈ range i, stageCharge (c:=c) G k T dt w j
  let left (w : Fin m → ℝ) := 3/(k:ℝ)*survivingSum G w (∑ j ∈ range i,dt j)
  have iStart : Integrable start μ := (integrable_const _).sub ci
  have iFees : Integrable fees μ := integrable_finsetSum _ (fun j _ => charged j)
  have iLeft : Integrable left μ := surv.const_mul _
  have iDiff : Integrable (fun w => start w-fees w) μ := iStart.sub iFees
  change _ ≤ 2*(Outcome.output G R μ).integratedRank-(Outcome.output G R μ).integratedCost
  rw [Outcome.output_profit G R μ pos ci]
  have comp : (∫ w, start w-fees w-left w ∂μ) ≤ ∫ w, ∑ p,R.weight w p*profit G w p ∂μ := by
    apply integral_mono_ae (iDiff.sub iLeft) (integrable_finsetSum _ (fun p _ => Outcome.weighted_profit_integrable G R μ pos ci p))
    filter_upwards [pos] with w hw
    exact stage_final_bound G rule k T dt hn w cn hk tp dp (fun e => (hw e).le) i
  apply le_trans _ comp
  rw [integral_sub iDiff iLeft,integral_sub iStart iFees]
  dsimp only [start,fees,left]
  rw [integral_sub (integrable_const (2*r)) ci,integral_const,integral_finsetSum _ (fun j _ => charged j),integral_const_mul,smul_eq_mul]
  change 2*(r*_) - _ - _ - _ ≤ _
  apply le_of_eq; ring

omit pos ci [IsFiniteMeasure μ] in
theorem family_laplace {I : Type*} [Fintype I] (F : MetricFamily I) (adm : F.Admissible) (cap : F.cycleMeasure ≤ volume)
    {u : ℝ} (up : 0<u) :
    (∑ i, ∫ w,survivingSum (F.graph i) w u ∂F.law i) ≤ 1/u := by
  let g := slotTest u 0
  have ig (i) (C : Finset (Fin (F.edges i))) : Integrable g ((F.law i).map (lengthOn C)) := by
    let := (adm i).1
    exact integrable_test up.le 0 _
  have each (i) : (∫ w,survivingSum (F.graph i) w u ∂F.law i) = ∫ z,g z ∂∑ C ∈ cycles (F.graph i),(F.law i).map (lengthOn C) := by
    let := (adm i).1
    rw [integral_finsetSum_measure (fun C _ => ig i C)]
    have int (C : Finset (Fin (F.edges i))) : Integrable (g ∘ lengthOn C) (F.law i) :=
      (integrable_map_measure (measurable_test _ _).aestronglyMeasurable (measurable_lengthOn C).aemeasurable).mp (ig i C)
    have pull (C : Finset (Fin (F.edges i))) : (∫ z,g z ∂(F.law i).map (lengthOn C)) = ∫ w,(g ∘ lengthOn C) w ∂F.law i :=
      integral_map (measurable_lengthOn C).aemeasurable (measurable_test _ _).aestronglyMeasurable
    simp_rw [pull]
    rw [← integral_finsetSum _ (fun C _ => int C)]
    apply integral_congr_ae
    filter_upwards [(adm i).2.2.1] with w wp
    apply sum_congr rfl
    intro C hc
    have positive : 0 < lengthOn C w := sum_pos (fun e _ => wp e) ((mem_cycles_iff _ C).mp hc).1.1
    change Real.exp (-u*lengthOn C w) = g (lengthOn C w)
    simp [g,slotTest,positive,Poisson.mass,neg_mul]
  have dom := integral_mono_measure cap (.of_forall (fun t => (test_bounds up.le 0 t).1))
    ((integrable_indicator_iff measurableSet_Ioi).mpr (slot_integrable up 0))
  change (∫ z,g z ∂F.cycleMeasure) ≤ ∫ z,(Set.Ioi (0:ℝ)).indicator (fun z => Poisson.mass (u*z) 0) z at dom
  rw [MetricFamily.cycleMeasure,integral_finsetSum_measure (fun i _ => integrable_finsetSum_measure.mpr fun C _ => ig i C),
    integral_indicator measurableSet_Ioi,slot_integral up] at dom
  simpa only [each] using dom

end
end DistinctCycleLengths.Mesh.Cutoff
