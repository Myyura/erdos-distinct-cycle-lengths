module

public import DistinctCycleLengths.ExhaustionPrune
public import DistinctCycleLengths.CutoffCycleInjection

/-! Metric laws of a finite list of labelled blocks retained from one
source graph. The weights of the edges are the original coordinate
projections and the cycle injection works on every length vector. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset MeasureTheory MetricFamily Mesh Mesh.Cutoff Mesh.BlockSplit Mesh.Subdivision Exhaustion
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n) (μ : Measure (Fin m→ℝ))
    (P : Finset (Mesh.Cutoff.Piece G))

def pieceModel : MetricFamily ↥P where
  edges p := (edges G p.val).card
  vertices p := (verts G p.val).card
  graph p := encoded G p.val.property.2.1
  law p := μ.map (lengths G p.val)

variable [IsFiniteMeasure μ] (pos : ∀ᵐ x ∂μ,∀ e,0<x e) (ci : Integrable (lengthOn univ) μ)

include pos ci in
theorem piece_admissible : (pieceModel G μ P).Admissible := by
  intro p
  let a := p.val
  have bc := Mesh.EarCount.block_connected (encoded_block G a.property.2.1 a.property.2.2)
  refine ⟨Measure.isFiniteMeasure_map μ _,(cut_iff_vertex _ _).mpr ?_,?_,?_⟩
  · change VertexConnected (encoded G a.property.2.1) (fun v => v ∈ univ) (fun _ => True)
    simpa using bc
  · change ∀ᵐ x ∂μ.map (lengths G a),∀ e,0<x e
    apply (ae_map_iff (measurable_lengths G a).aemeasurable ?_).mpr
    · exact pos.mono (fun _ hx e => hx _)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  · apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable (measurable_lengths G a).aemeasurable).mpr
    change Integrable (fun x => lengthOn univ (lengths G a x)) μ
    simp_rw [restricted_cost]
    exact piece_integrable G μ pos ci a

def pieceFamily := Family.ofFamily (pieceModel G μ P) (piece_admissible G μ P pos ci)

def pieceCycleLaw (p : Mesh.Cutoff.Piece G) : Measure ℝ :=
  ∑ s ∈ cycles (encoded G p.property.2.1), μ.map (lengthOn (s.map (edgeEmbedding (edges G p))))

theorem piece_bills :
    (pieceFamily G μ P pos ci).rank=(∑ p∈P,(pieceRank G p:ℝ))*μ.real Set.univ ∧
    (pieceFamily G μ P pos ci).cost=∫ x,∑ p∈P,pieceCost G x p ∂μ ∧
    (pieceFamily G μ P pos ci).cycles=∑ p∈P,pieceCycleLaw G μ p := by
  obtain ⟨r,c,q⟩ := Family.of_budgets (pieceModel G μ P) (piece_admissible G μ P pos ci)
  refine ⟨r.trans ?_,c.trans ?_,q.trans ?_⟩
  · change (∑ p : ↥P,(pieceRank G p.val:ℝ)*(μ.map (lengths G p.val)).real Set.univ) = _
    simp only [measureReal_def,Measure.map_apply (measurable_lengths G _) MeasurableSet.univ,Set.preimage_univ]
    rw [sum_mul]
    exact sum_coe_sort P (fun p => (pieceRank G p:ℝ)*(μ Set.univ).toReal)
  · rw [integral_finsetSum _ (fun p _ => piece_integrable G μ pos ci p)]
    change (∑ p : ↥P, ∫ x,lengthOn univ x ∂μ.map (lengths G p.val)) = _
    simp_rw [integral_map (measurable_lengths G _).aemeasurable (measurable_lengthOn _).aestronglyMeasurable,restricted_cost]
    exact sum_coe_sort P (fun p => ∫ x,pieceCost G x p ∂μ)
  · have push (p : Mesh.Cutoff.Piece G) (s : Finset (Fin (edges G p).card)) :
        (μ.map (lengths G p)).map (lengthOn s)=μ.map (lengthOn (s.map (edgeEmbedding (edges G p)))) := by
      rw [Measure.map_map (measurable_lengthOn _) (measurable_lengths G p)]
      exact congrArg (Measure.map · μ) (funext (restricted_length G p s))
    change (∑ p : ↥P,∑ s ∈ cycles (encoded G p.val.property.2.1),(μ.map (lengths G p.val)).map (lengthOn s)) = _
    rw [← sum_coe_sort P (pieceCycleLaw G μ)]
    exact sum_congr rfl fun p _ => sum_congr rfl fun s _ => push p.val s

omit [IsFiniteMeasure μ] in
theorem piece_cycle_bound (sep : Separate G P) :
    ∑ p∈P,pieceCycleLaw G μ p ≤ ∑ s∈cycles G,μ.map (lengthOn s) := by
  let f (b : ↥(cycles G)) := μ.map (lengthOn b.val)
  have eq (p : ↥P) : (∑ s : ↥(cycles (encoded G p.val.property.2.1)),f (cycleSource (P:=P) G ⟨p,s⟩)) =
      pieceCycleLaw G μ p.val := sum_coe_sort (cycles (encoded G p.val.property.2.1)) (fun s : Finset (Fin (edges G p.val).card) => μ.map (lengthOn (s.map (edgeEmbedding (edges G p.val)))))
  rw [← sum_coe_sort P,← sum_coe_sort (cycles G)]
  change (∑ p : ↥P, pieceCycleLaw G μ p.val) ≤ ∑ a,f a
  simp_rw [← eq]
  rw [← Fintype.sum_sigma']
  let e : RetainedCycle G P ↪ ↥(cycles G) := ⟨cycleSource G,(sample_cycle_injection G sep).1⟩
  change (∑ a,f (e a)) ≤ _
  rw [← sum_map (f:=f) univ e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bot_le)

def PieceReady (k : ℕ) (δ c B : ℝ) (p : Mesh.Cutoff.Piece G) :=
  let A := encoded G p.property.2.1
  (cycles A).card≤k^2 ∧ RateTest A (δ*(k:ℝ)^2) (c*(k:ℝ)^2) (B*Real.log k)

theorem piece_ready {k : ℕ} {δ c B : ℝ} (ready : ∀ p∈P,PieceReady G k δ c B p) :
    (pieceFamily G μ P pos ci).Ready k δ c B := by
  let e := (Fintype.equivFin ↥P).symm
  exact ⟨fun i => (ready (e i).val (e i).property).1,fun i => (ready (e i).val (e i).property).2⟩

end
end DistinctCycleLengths.Stations
