module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def basis21 : List (Fin sphereRow21.base.edges × ℕ) := [(⟨23, by decide⟩, 8397355), (⟨24, by decide⟩, 16908941), (⟨25, by decide⟩, 34087206), (⟨26, by decide⟩, 71829781), (⟨27, by decide⟩, 140512280), (⟨28, by decide⟩, 268470355), (⟨29, by decide⟩, 536891443), (⟨30, by decide⟩, 1074794773), (⟨31, by decide⟩, 2147762342), (⟨32, by decide⟩, 4295131334), (⟨33, by decide⟩, 8592295053), (⟨34, by decide⟩, 17179935819), (⟨35, by decide⟩, 34360852806)]
private def weights21 : List ℤ := [-144744, 158348, 117245, -49786, 7594, 117245, -144744, 103551, 46171, -144744, 113190, 298521, -144744, 103551, 46171, -49786, 7594, 117245, -59425, -244756, 117245, -144744, -144744, 117245, 158348, -59425, 117245, 158348, 113190, 117245, 158348, -244756, -144744, 117245, 298521, -144744]
private theorem topology21 : basisOK sphereRow21 [12598322, 245956, 3932936, 4197392, 8400928, 49216, 196736, 786688, 3146240, 1024, 4196352, 8392704, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608] basis21 := by decide +kernel
private theorem shifts21 : List.ofFn (sphereRow21.hashCoord 1) = weights21 := by decide +kernel
private theorem words21 : visitWords weights21 [8397355, 16908941, 34087206, 71829781, 140512280, 268470355, 536891443, 1074794773, 2147762342, 4295131334, 8592295053, 17179935819, 34360852806] 0 = true := by
  iterate 7 all_goals apply visit_cons
  all_goals decide +kernel

theorem positive21 : ∀ C ∈ Mesh.cycles sphereRow21.base.graph, 0 < sphereRow21.shiftSquare C :=
  sphereRow21.checked_shift_pos 1 _ basis21 topology21 weights21 shifts21 words21

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
