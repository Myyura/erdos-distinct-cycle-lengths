module
public import DistinctCycleLengths.PaperCoverageStationTails
public import DistinctCycleLengths.OpeningMetricTruncation

/-! Lemma 4.9 for Borel inputs on arbitrarily many finite graph types.
All tests share one subsequence; each output uses finitely many types. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Poisson Mesh.Cutoff Exhaustion Stations
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

theorem lemma_4_9_general {I : ℕ→Type*} (F : (j : ℕ)→MetricFamily (I j))
    (D : (j : ℕ)→Decoration (F j)) (adm : ∀j,(F j).Admissible)
    {r m : ℕ→ℝ} (rank : ∀ j,HasSum (typeRank (F j)) (r j)) (cost : ∀ j,HasSum (typeCost (F j)) (m j))
    {R M : ℝ} (bud : ∀j,Measure.sum (typeCycles (F j))≤volume ∧ r j≤R ∧ m j≤M)
    (tight : ∀ ε : ℝ,0<ε → ∃ H : ℕ,∀ h≥H,∀ᶠ j : ℕ in atTop,
      (∑' i,stationTerm (F j) (D j) h i)≤ε ∧ (∑' i,backgroundTerm (F j) (D j) h i)≤ε) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∀ δ c B : ℝ,0<δ → 0<c → 0<B → ∀ ρ : ℝ,0<ρ →
      ∀ᶠ k : ℕ in atTop,∀ᶠ j : ℕ in atTop,
        ∃ Y : Family,Y.Blocks ∧ Y.Affordable ∧ Y.Ready k δ c B ∧ Y.cycles≤Measure.sum (typeCycles (F (φ j))) ∧
          2*r (φ j)-m (φ j)-(6*(3*M+2*R+6)+ρ)/k≤Y.profit := by
  let η (j : ℕ) := 1/((j:ℝ)+1)
  choose s hs using fun j => Structure.close_metric_part (F j) (adm j) (rank j) (cost j) (show 0<η j by dsimp [η]; positivity)
  let S (j) := finiteDecorated (F j) (D j) (adm j) (s j)
  have sizes (j) : (S j).carrier.rank≤r j ∧ r j-(S j).carrier.rank≤η j ∧ (S j).carrier.cost≤m j ∧
      (S j).carrier.cycles≤Measure.sum (typeCycles (F j)) := hs j
  have ft : Tight S := by
    intro ε ep
    obtain ⟨H,late⟩ := tight ε ep
    refine ⟨H,fun h ge => ?_⟩
    filter_upwards [late h ge] with j ok
    have b := finite_tails (F j) (D j) (adm j) (s j) h (rank j).summable (cost j).summable
    exact ⟨b.1.trans ok.1,b.2.trans ok.2⟩
  obtain ⟨φ,mono,all⟩ := lemma_4_9_subsequence S ft (fun j =>
    ⟨(sizes j).2.2.2.trans (bud j).1,(sizes j).1.trans (bud j).2.1,(sizes j).2.2.1.trans (bud j).2.2⟩)
  refine ⟨φ,mono,?_⟩
  intro δ c B dp cp bp ρ rp
  have van : Tendsto (fun j => η (φ j)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  filter_upwards [all δ c B dp cp bp (ρ/2) (half_pos rp),eventually_ge_atTop 1] with k rows hk
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr (by omega)
  filter_upwards [rows,van.eventually_lt_const (show 0<ρ/(4*k) by positivity)] with j existsRow close
  obtain ⟨Y,block,aff,ready,sub,pay⟩ := existsRow
  refine ⟨Y,block,aff,ready,sub.trans (sizes _).2.2.2,?_⟩
  have rlim := (sizes (φ j)).2.1
  have mlim := (sizes (φ j)).2.2.1
  unfold Family.profit at pay ⊢
  have identity : (6*(3*M+2*R+6)+ρ)/(k:ℝ)=(6*(3*M+2*R+6)+ρ/2)/k+2*(ρ/(4*k)) := by ring
  rw [identity]
  linarith only [pay,rlim,mlim,close]

end DistinctCycleLengths
