module
public import DistinctCycleLengths.RigidApexPairs
public import DistinctCycleLengths.RigidRemovable
public import DistinctCycleLengths.PaperReductions

/-! The rigid cycle counts, balanced cuts and their consequences for
metric cutoffs, prescribed-order matching and the finite programs. -/
@[expose] public section
namespace DistinctCycleLengths
open Mesh Mesh.Cutoff RigidApex MeasureTheory MetricFamily
open Mesh.Poisson
open scoped Classical

theorem rigid_apex_inputs : ApexInputs :=
  ⟨fun F _ _ ne => apex_pairs_lower F.graph F.rigid (independent_apex_pairs F) ne,reduction_avoiding⟩

theorem lemma_4_1 (F : Skeleton) :
    (∀ e f : F.Edge,e≠f → apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card) ∧
    (∀ e : F.Edge,apexNumber F.graph * sizeRank F.graph ≤ 4000*(markedCycles F.graph e).card) ∧
    apexNumber F.graph * (sizeRank F.graph)^2 ≤ 4000*(actualCycles F.graph).card :=
  rigid_count_from_pairs rigid_apex_inputs F

theorem lemma_4_3 : WholeBalancedCuts 256000 := Structure.balanced_block_cut_from_pairs rigid_apex_inputs

theorem theorem_1_3 : Paper.effectiveApproximation := theorem_1_3_of_balanced ⟨256000,by norm_num,lemma_4_3⟩

theorem lemma_4_7 {I : Type*} (F : MetricFamily I) (adm : F.Admissible)
    (cap : Measure.sum (typeCycles F) ≤ volume) {u η : ℝ} (cost : HasSum (typeCost F) u)
    {k : ℕ} (hk : 2≤k) (ep : 0<η) :
    ∃ h : ℕ, ∃ H : MetricFamily (Fin h), H.Admissible ∧ H.cycleMeasure ≤ Measure.sum (typeCycles F) ∧
      (∀ p,isCyclicBlock (H.graph p)=true) ∧ (∀ p,(cycles (H.graph p)).card ≤ k^2) ∧
      H.integratedRank ≤ ∑' i,typeRank F i ∧ H.integratedCost ≤ u ∧
      2*(∑' i,typeRank F i) - u - (24*256000+58)*u^((1:ℝ)/4)/k-η ≤ 2*H.integratedRank-H.integratedCost :=
  cost_cutoff_of_partitions F adm cap cost (by norm_num) lemma_4_3 hk ep

theorem lemma_4_8 : PrescribedMeshMatching := by
  obtain ⟨_,b,_,bp,errors⟩ := theorem_1_3.1
  exact prescribed_matching_of_mesh_upper ⟨b,bp,errors.mono (fun _ bounds => bounds.2)⟩

theorem lemma_4_9 : Exhaustion.Packets49 := stations_packing_of_balanced (by norm_num) lemma_4_3

open Filter Exhaustion in
theorem lemma_4_9_subsequence {R M : ℝ} (S : ℕ → Decorated) (tight : Tight S)
    (bud : ∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ δ c B : ℝ,0<δ → 0<c → 0<B → ∀ ρ : ℝ,0<ρ →
      ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
        ∃ Y : Family,Y.Blocks ∧ Y.Affordable ∧ Y.Ready k δ c B ∧ Y.cycles≤(S (φ j)).carrier.cycles ∧
          (S (φ j)).carrier.profit-(6*(3*M+2*R+6)+ρ)/k ≤ Y.profit :=
  lemma_4_9_of_balanced (by norm_num) lemma_4_3 S tight bud

end DistinctCycleLengths
