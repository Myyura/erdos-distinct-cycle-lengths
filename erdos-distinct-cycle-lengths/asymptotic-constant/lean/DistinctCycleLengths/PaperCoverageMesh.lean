module
public import DistinctCycleLengths.PaperCoverageBlockLaws

/-! Lemma 3.3 for arbitrary metric multigraphs, with true Euler rank
on disconnected graph types and one common cycle lift on each retained
sample. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset MeasureTheory MetricFamily Cutoff BlockSplit Filter
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} (F : MetricFamily I) {k : ℕ}

def typeEulerRank (i : I) := (eulerRank (F.graph i):ℝ)*(F.law i).real Set.univ

/-- The rank uses all connected components, including isolated vertices.
The finite family consists of actual columns of the mesh LP. -/
theorem rounding_arbitrary_graphs (hk : 0<k)
    (laws : ∀i, IsFiniteMeasure (F.law i) ∧ (∀ᵐ x ∂F.law i, ∀e,0<x e) ∧ Integrable (lengthOn univ) (F.law i))
    (capacity : Measure.sum (typeCycles F) ≤ volume) (bounded : ∀i,BoundedBlocks (F.graph i) k)
    {R M : ℝ} (rank : HasSum (typeEulerRank F) R) (cost : HasSum (typeCost F) M) :
    ∃ y∈feasible (@multiplicity k),(∀b,0<y b → roundedOrigin F b ∧ blockEdges b≤2*k*blockRank b) ∧
      2*R-M-2/(k:ℝ)≤objective blockRank blockEdges k y := by
  let keep (b : MeshBlock k) := roundedOrigin F b ∧ blockEdges b≤2*k*blockRank b
  obtain ⟨y,hy,supp,maximal⟩ := exists_supported_maximizer keep (@multiplicity k) catalogue_uses_slot blockRank blockEdges k
  refine ⟨y,hy,fun b hb => by by_contra no; exact (supp b no ▸ hb).false,?_⟩
  apply le_of_tendsto' (((rank.const_mul 2).sub cost).sub_const (2/(k:ℝ)))
  intro S
  let H (i : ↥S) := blockLaws (F.graph i.val) (F.law i.val)
  let T := assembleFamily H
  have info (i : ↥S) := @blockLaws_budgets _ _ (F.graph i.val) (F.law i.val) (laws i.val).1 (laws i.val).2.1 (laws i.val).2.2
  have adm : T.Admissible := fun ⟨i,p⟩ => (info i).1 p
  have cap : T.cycleMeasure ≤ volume := by
    rw [show T.cycleMeasure = _ from assemble_cycles H]
    exact (sum_le_sum (fun i _ => (info i).2.2.2)).trans ((finitePart_cycle_le F S).trans capacity)
  have rankS : T.integratedRank = ∑ i∈S,typeEulerRank F i := by
    rw [show T.integratedRank = _ from assemble_rank H,← sum_coe_sort S]
    exact sum_congr rfl (fun i _ => (info i).2.1)
  have costS : T.integratedCost ≤ ∑ i∈S,typeCost F i := by
    rw [show T.integratedCost = _ from assemble_cost H,← sum_coe_sort S]
    exact sum_le_sum (fun i _ => (info i).2.2.1)
  obtain ⟨z,hz,support,profit⟩ := rounding_feasible_supported T hk adm cap (roundedOrigin F) (fun ⟨i,p⟩ a => by
    let G := F.graph i.val
    obtain ⟨q,hit,slots,bill⟩ := sample_ranked_rows ((H i).graph p) (fun e => (a e).val) hk (vertices_pos T adm ⟨i,p⟩)
      (boundedBlocks_of_count _ (blockLaws_counts G (F.law i.val) (bounded i.val) p))
    obtain ⟨x,⟨ext⟩⟩ := blockLaws_extend G (F.law i.val) p a
    exact ⟨q,fun b hb => ⟨i.val,x,⟨(hit b hb).some.trans ext⟩⟩,slots,bill⟩)
  obtain ⟨w,hw,good,gain⟩ := remove_negative hk _ z hz support
  have best := maximal w hw (fun b bad => le_antisymm (le_of_not_gt fun yes => bad (good b yes)) (hw.1 b))
  apply le_trans _ (profit.trans (gain.trans best))
  rw [rankS]
  linarith only [costS]

end DistinctCycleLengths.Mesh.Poisson
