module
public import DistinctCycleLengths.StationPacketNormalization
public import DistinctCycleLengths.StationPacking
public import DistinctCycleLengths.StructureEscaping
public import DistinctCycleLengths.RigidStandardInputs

/-! The packet lemma with one common subsequence for all tests, and the
remaining graph-theoretic dependencies of the prescribed-order rate. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter MeasureTheory Exhaustion Mesh.Cutoff

theorem lemma_4_9_of_balanced {C : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C)
    {R M : ℝ} (S : ℕ → Decorated) (tight : Tight S)
    (bud : ∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ δ c B : ℝ,0<δ → 0<c → 0<B → ∀ ρ : ℝ,0<ρ →
      ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
        ∃ Y : Family,Y.Blocks ∧ Y.Affordable ∧ Y.Ready k δ c B ∧ Y.cycles≤(S (φ j)).carrier.cycles ∧
          (S (φ j)).carrier.profit-(6*(3*M+2*R+6)+ρ)/k ≤ Y.profit :=
  Stations.strong_packet_limit cn cuts Stations.finite_packet_split S tight bud

theorem lemma_4_10_of_structure {C : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C)
    (structural : Structure46) : UniformRateMeshes :=
  uniform_meshes_of_balanced_structure_packets cn cuts structural (stations_packing_of_balanced cn cuts)

theorem paper_main_of_graph_inputs (pairs : RigidApex.IndependentPairBound) (remove : RigidApex.TwoRemovableEdges)
    (structural : Structure.EscapingStructure) :
    Paper.limitFormula ∧ Paper.prescribedOrderRate ∧ Paper.effectiveApproximation ∧ Paper.numericalBounds :=
  main_theorems_of_rigid_and_structure (RigidApex.deletionInputs_of_standard pairs remove) (Structure.structure_of_escaping structural)

end DistinctCycleLengths
