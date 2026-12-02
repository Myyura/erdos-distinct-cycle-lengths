module
public import DistinctCycleLengths.PaperCoverageComponents
public import DistinctCycleLengths.StationPieceLaw
public import DistinctCycleLengths.PaperCoverageRounding

/-! Projection of a metric law on a disconnected graph onto its cyclic
blocks. All Euler rank survives, wasted bridge cost is discarded, and
every retained cycle comes from the given edge labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily BlockSplit Subdivision Stations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n) (μ : Measure (Fin m→ℝ))

def blockLaws := pieceModel G μ (allBlocks G)

theorem blockLaws_budgets [IsFiniteMeasure μ] (wp : ∀ᵐ x ∂μ,∀e,0<x e)
    (ci : Integrable (lengthOn univ) μ) : (blockLaws G μ).Admissible ∧
    (blockLaws G μ).integratedRank = (eulerRank G:ℝ)*μ.real Set.univ ∧
    (blockLaws G μ).integratedCost ≤ ∫ x,lengthOn univ x ∂μ ∧
    (blockLaws G μ).cycleMeasure ≤ ∑ s∈cycles G,μ.map (lengthOn s) := by
  let P := allBlocks G
  let h := piece_admissible G μ P wp ci
  obtain ⟨r,c,s⟩ := piece_bills G μ P wp ci
  obtain ⟨r',c',s'⟩ := Exhaustion.Family.of_budgets (pieceModel G μ P) h
  refine ⟨h,r'.symm.trans (r.trans ?_),c'.symm.trans_le (c.trans_le ?_),s'.symm.trans_le (s.trans_le ?_)⟩
  · rw [← Nat.cast_sum,(allBlocks_spec G).2]
  · apply integral_mono_ae (integrable_finsetSum _ (fun p _ => piece_integrable G μ wp ci p)) ci
    filter_upwards [wp] with x hx
    exact cost_bound G P (allBlocks_spec G).1 univ (fun _ _ => subset_univ _) x (fun e => (hx e).le)
  · exact piece_cycle_bound G μ P (allBlocks_spec G).1

theorem blockLaws_counts {k : ℕ} (bound : BoundedBlocks G k) (p : ↥(allBlocks G)) :
    (cycles ((blockLaws G μ).graph p)).card ≤ k^2 :=
  (leaf_estimates G (fun _ => 0) p.val.property.2.1).1.trans (inside_bound G bound ⟨_,p.val.property.2.1,p.val.property.2.2⟩)

theorem blockLaws_extend {k : ℕ} (p : ↥(allBlocks G)) (a : Poisson.samples k ((blockLaws G μ).edges p)) :
    ∃ x : Poisson.samples k m, Nonempty (RankedCycleMap ((blockLaws G μ).graph p) (fun j => (a j).val) G (fun j => (x j).val)) := by
  let e := edgeEmbedding (edges G p.val)
  let x : Poisson.samples k m := Function.extend e a (fun _ => 0)
  have eq (j) : x (e j) = a j := e.injective.extend_apply ..
  refine ⟨x,?_⟩
  have same : (fun i => (x i).val) ∘ e = fun i => (a i).val := funext (fun i => congrArg Fin.val (eq i))
  rw [← same]
  exact ⟨RankedCycleMap.encoded G (fun i => (x i).val) p.val.property.2.1⟩

end DistinctCycleLengths.Mesh.Cutoff
