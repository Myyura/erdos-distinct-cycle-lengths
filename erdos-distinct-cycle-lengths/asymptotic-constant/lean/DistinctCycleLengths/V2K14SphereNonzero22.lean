module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem positive22 : ∀ C ∈ Mesh.cycles sphereRow22.base.graph, 0 < sphereRow22.shiftSquare C :=
  sphereRow22.positive_hash 0 (by decide +kernel)

theorem positive23 : ∀ C ∈ Mesh.cycles sphereRow23.base.graph, 0 < sphereRow23.shiftSquare C :=
  sphereRow23.positive_hash 0 (by decide +kernel)

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
