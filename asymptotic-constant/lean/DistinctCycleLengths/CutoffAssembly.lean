module

public import DistinctCycleLengths.CutoffStageIntegral
public import DistinctCycleLengths.CutoffOutputResources

/-! Reassembling all source graph types retains the common Lebesgue
capacity. In particular the survival charge is paid once for the whole
family, independently of the number of source types. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily Subdivision BlockSplit
open scoped Classical BigOperators
noncomputable section

variable {I : Type*} {L : I → Type*}
def assembleFamily (H : ∀ i, MetricFamily (L i)) : MetricFamily ((i:I) × L i) where
  edges p := (H p.1).edges p.2
  vertices p := (H p.1).vertices p.2
  graph p := (H p.1).graph p.2
  law p := (H p.1).law p.2

theorem assemble_rank [Fintype I] [∀ i, Fintype (L i)] (H : ∀ i,MetricFamily (L i)) :
    (assembleFamily H).integratedRank = ∑ i,(H i).integratedRank := by simp [assembleFamily,integratedRank,Fintype.sum_sigma]; rfl

theorem assemble_cost [Fintype I] [∀ i, Fintype (L i)] (H : ∀ i,MetricFamily (L i)) :
    (assembleFamily H).integratedCost = ∑ i,(H i).integratedCost := by simp [assembleFamily,integratedCost,Fintype.sum_sigma]; rfl

theorem assemble_cycles [Fintype I] [∀ i, Fintype (L i)] (H : ∀ i,MetricFamily (L i)) :
    (assembleFamily H).cycleMeasure = ∑ i,(H i).cycleMeasure := by simp [assembleFamily,cycleMeasure,Fintype.sum_sigma]; rfl

variable [Fintype I] (F : MetricFamily I) (adm : F.Admissible) {c : ℝ} (rules : ∀ i,BalancedRule (F.graph i) c)
    (k : ℕ) (T dt : ℕ → ℝ) (dp : ∀ j,0≤dt j)

omit [Fintype I] in
include adm in
theorem vertices_pos (i) : 0 < F.vertices i :=
  let x := ((cut_iff_vertex _ _).mp (adm i).2.1).1.choose
  (show x.val < F.vertices i from x.isLt).trans_le' (Nat.zero_le _)

def byType (t : ℕ) (i : I) := Outcome.output (F.graph i)
  (stageOutcome (F.graph i) (rules i) k T dt (vertices_pos F adm i) dp t) (F.law i)

def allCharges (t : ℕ) := ∑ i,∫ w, stageCharge (c:=c) (F.graph i) k T dt w t ∂F.law i
def allSurvival (time : ℝ) := ∑ i,∫ w,survivingSum (F.graph i) w time ∂F.law i

theorem assembly_bounds (cn : 0≤c) (hk : 2 ≤ k) (tp : ∀ t,0<T t) (t) :
    let H := assembleFamily (byType F adm rules k T dt dp t)
    H.Admissible ∧ H.cycleMeasure ≤ F.cycleMeasure ∧ (∀ p,isCyclicBlock (H.graph p)=true) ∧
    (∀ p,(cycles (H.graph p)).card ≤ k^2) ∧ H.integratedRank ≤ F.integratedRank ∧ H.integratedCost ≤ F.integratedCost ∧
    2*F.integratedRank-F.integratedCost-(∑ j ∈ range t,allCharges (c:=c) F k T dt j)-
      3/(k:ℝ)*allSurvival F (∑ j ∈ range t,dt j) ≤ 2*H.integratedRank-H.integratedCost := by
  let H := byType F adm rules k T dt dp t
  let R (i) := stageOutcome (F.graph i) (rules i) k T dt (vertices_pos F adm i) dp t
  have cap (i) : Outcome.Conservative (F.graph i) (R i) := stage_conservative (F.graph i) (rules i) k T dt (vertices_pos F adm i) dp cn hk tp t
  have resource (i) : (H i).integratedRank ≤ (((F.edges i+1-F.vertices i:ℕ):ℝ)*(F.law i).real Set.univ) ∧
      (H i).integratedCost ≤ ∫ w,lengthOn univ w ∂F.law i := by
    let := (adm i).1
    exact stage_resources (F.graph i) (F.law i) (adm i).2.2.1 (rules i) T dt (vertices_pos F adm i) cn hk tp dp t (adm i).2.2.2 (adm i).2.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro ⟨i,p⟩
    let := (adm i).1
    exact Outcome.output_admissible (F.graph i) (R i) (F.law i) (adm i).2.2.1 (adm i).2.2.2 p
  · rw [assemble_cycles]
    exact sum_le_sum (fun i _ => Outcome.output_cycleMeasure (F.graph i) (R i) (F.law i) (cap i) (adm i).2.2.1)
  · intro ⟨i,p⟩; exact encoded_block (F.graph i) p.val.property.2.1 p.val.property.2.2
  · intro ⟨i,p⟩; exact Outcome.output_count (F.graph i) (R i) (F.law i) p
  · rw [assemble_rank]; exact sum_le_sum fun i _ => (resource i).1
  · rw [assemble_cost]; exact sum_le_sum fun i _ => (resource i).2
  · have localBound (i) := @integrated_stage _ _ (F.graph i) c (rules i) k T dt (vertices_pos F adm i) (F.law i) (adm i).1
      (adm i).2.2.1 (adm i).2.2.2 cn hk tp dp t
    have bound := sum_le_sum (s:=univ) (fun i _ => localBound i)
    change _ ≤ ∑ i, (2*(H i).integratedRank-(H i).integratedCost) at bound
    change _ ≤ 2*(assembleFamily H).integratedRank-(assembleFamily H).integratedCost
    rw [assemble_rank,assemble_cost,mul_sum,← sum_sub_distrib]
    apply le_trans _ bound
    simp only [sum_sub_distrib,← mul_sum,integratedRank,integratedCost,allSurvival,allCharges]
    rw [sum_comm (s:=range t) (t:=univ)]

end
end DistinctCycleLengths.Mesh.Cutoff
