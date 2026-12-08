module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem positive26 : ∀ C ∈ Mesh.cycles sphereRow26.base.graph, 0 < sphereRow26.shiftSquare C :=
  sphereRow26.positive_hash 0 (by decide +kernel)

theorem positive27 : ∀ C ∈ Mesh.cycles sphereRow27.base.graph, 0 < sphereRow27.shiftSquare C :=
  sphereRow27.positive_hash 0 (by decide +kernel)

theorem positive28 : ∀ C ∈ Mesh.cycles sphereRow28.base.graph, 0 < sphereRow28.shiftSquare C :=
  sphereRow28.positive_hash 0 (by decide +kernel)

theorem positive29 : ∀ C ∈ Mesh.cycles sphereRow29.base.graph, 0 < sphereRow29.shiftSquare C :=
  sphereRow29.positive_hash 0 (by decide +kernel)

theorem positive30 : ∀ C ∈ Mesh.cycles sphereRow30.base.graph, 0 < sphereRow30.shiftSquare C :=
  sphereRow30.positive_hash 0 (by decide +kernel)

theorem positive31 : ∀ C ∈ Mesh.cycles sphereRow31.base.graph, 0 < sphereRow31.shiftSquare C :=
  sphereRow31.positive_hash 0 (by decide +kernel)

theorem positive32 : ∀ C ∈ Mesh.cycles sphereRow32.base.graph, 0 < sphereRow32.shiftSquare C :=
  sphereRow32.positive_hash 0 (by decide +kernel)

theorem positive33 : ∀ C ∈ Mesh.cycles sphereRow33.base.graph, 0 < sphereRow33.shiftSquare C :=
  sphereRow33.positive_hash 0 (by decide +kernel)

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
