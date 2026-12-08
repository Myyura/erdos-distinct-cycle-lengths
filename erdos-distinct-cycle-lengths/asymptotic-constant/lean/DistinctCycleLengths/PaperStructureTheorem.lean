module
public import DistinctCycleLengths.OpeningSequence
public import DistinctCycleLengths.OpeningMetricTruncation
public import DistinctCycleLengths.PaperRateTheorem

/-! Lemma 4.6 for Borel laws on arbitrary families of graph types.
The sample-level witness records which types were kept, which blocks
are unchanged, and all edge groups used for each opened source block. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Poisson Exhaustion Structure
open scoped Classical Topology

theorem lemma_4_6 {I : ℕ→Type*} (F : (j : ℕ)→MetricFamily (I j)) (adm : ∀j,(F j).Admissible)
    (blocks : ∀j i,isCyclicBlock ((F j).graph i)=true) {r m : ℕ→ℝ}
    (rank : ∀j,HasSum (typeRank (F j)) (r j)) (cost : ∀j,HasSum (typeCost (F j)) (m j))
    {κ R : ℝ} (bound : ∀j,r j≤R)
    (quad : ∀j i,((cycles ((F j).graph i)).card:ℝ)≤κ*((((F j).edges i+1-(F j).vertices i:ℕ):ℝ))^2) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∃ H : ℕ→Decorated,
      (∀ ε : ℝ,0<ε → ∃ k : ℕ,∀ h≥k,∀j,
        returnedTail (H j) h≤ε ∧ (H j).data.stationTail h≤ε ∧ (H j).data.backgroundTail h≤ε) ∧
      (∀j,∃ (s : Finset (I (φ j))) (b : (truncation (F (φ j)) (adm _) s).Blocks),
        SampleOpening (truncation (F (φ j)) (adm _) s) b (H j)) ∧
      (∀j,(H j).carrier.cycles≤Measure.sum (typeCycles (F (φ j))) ∧ (H j).carrier.rank≤r (φ j) ∧ (H j).carrier.cost≤m (φ j)) ∧
      Tendsto (fun j => r (φ j)-(H j).carrier.rank) atTop (𝓝 0) := by
  let η (j : ℕ) := 1/((j:ℝ)+1)
  choose s hs using fun j => close_metric_part (F j) (adm j) (rank j) (cost j) (show 0<η j by dsimp [η]; positivity)
  let S j := truncation (F j) (adm j) (s j)
  have bk (j) : (S j).Blocks := fun i => blocks j (keptLabel (F j) (adm j) (s j) i)
  have qb (j) (i : Fin (S j).size) : ((S j).count i:ℝ)≤(max κ 1)*((S j).blockRank i:ℝ)^2 :=
    (quad j (keptLabel (F j) (adm j) (s j) i)).trans (mul_le_mul_of_nonneg_right (le_max_left κ 1) (sq_nonneg _))
  obtain ⟨φ,mono,H,tight,rows,cap,lost⟩ := sequence_opening graph_openings
    (zero_lt_one.trans_le (le_max_right κ 1)) S bk (fun j => (hs j).1.trans (bound j)) qb
  refine ⟨φ,mono,H,tight.all_tails,fun j => ⟨s _,bk _,rows j⟩,fun j =>
    ⟨(cap j).1.trans (hs _).2.2.2,(cap j).2.1.trans (hs _).1,(cap j).2.2.trans (hs _).2.2.1⟩,?_⟩
  have err : Tendsto (fun j => η (φ j)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact .of_forall fun j => ha.trans_le (sub_nonneg.mpr ((cap j).2.1.trans (hs _).1))
  · intro a ha
    filter_upwards [err.eventually_lt_const (half_pos ha),lost (a/2) (half_pos ha)] with j small low
    have rem : r (φ j)-(S (φ j)).rank≤η (φ j) := (hs _).2.1
    linarith only [small,low,rem]

end DistinctCycleLengths
