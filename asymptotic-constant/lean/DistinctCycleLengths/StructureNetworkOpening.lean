module
public import DistinctCycleLengths.RootedNetworkModel
public import DistinctCycleLengths.StructureOpeningGraph

/-! The graph-level conclusion required after detaching a large private
station. The rank and branching rosters precede the choice of threshold. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Mesh Mesh.Subdivision NetworkBudget TwoTrees
noncomputable section

def networkGraph (N : Network) : Edges N.edgeCount (Fintype.card (External (Fin N.insideCount))) :=
  labelled (Equiv.refl (Fin N.edgeCount)) (Fintype.equivFin (External (Fin N.insideCount))) N.graph


def NetworkOpenings : Prop :=
  ∃ A D : ℝ,0≤A ∧ 0≤D ∧ ∀ N : Network,∃ r q : RankList,
    (r.total:ℝ)+(q.total:ℝ)≤D*N.paths ∧
    ∀ U : ℕ,4≤U → Nonempty (GraphOpening (networkGraph N) r q (U^2) U A)

end
end DistinctCycleLengths.Structure
