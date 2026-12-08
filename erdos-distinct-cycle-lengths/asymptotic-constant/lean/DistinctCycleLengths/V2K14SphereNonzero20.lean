module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def basis20 : List (Fin sphereRow20.base.edges × ℕ) := [(⟨21, by decide⟩, 2695755), (⟨22, by decide⟩, 5808454), (⟨23, by decide⟩, 8671430), (⟨24, by decide⟩, 17109579), (⟨25, by decide⟩, 33562822), (⟨26, by decide⟩, 67114059), (⟨27, by decide⟩, 134267264), (⟨28, by decide⟩, 268437555), (⟨29, by decide⟩, 537004568), (⟨30, by decide⟩, 1073742891), (⟨31, by decide⟩, 2147483925), (⟨32, by decide⟩, 4296180493)]
private def weights20 : List ℤ := [-168078, -81092, 184451, -70312, -146487, -168078, 184451, 184451, -46135, 92054, 628607, 628607, -168078, 92054, -146487, 184451, 184451, -168078, 92054, -70312, -81092, -146487, -168078, -70312, 628607, 628607, 184451, -168078, -70312, 92054, -146487, 184451, 184451]
private theorem topology20 : basisOK sphereRow20 [400434, 1597636, 2196232, 396304, 4128, 64, 1597568, 33024, 2163200, 394240, 2048, 4096, 532480, 1064960, 32768, 2162688, 131072, 262144, 524288, 1048576, 2097152] basis20 := by decide +kernel
private theorem shifts20 : List.ofFn (sphereRow20.hashCoord 1) = weights20 := by decide +kernel
private theorem words20 : visitWords weights20 [2695755, 5808454, 8671430, 17109579, 33562822, 67114059, 134267264, 268437555, 537004568, 1073742891, 2147483925, 4296180493] 0 = true := by
  iterate 6 all_goals apply visit_cons
  all_goals decide +kernel

theorem positive20 : ∀ C ∈ Mesh.cycles sphereRow20.base.graph, 0 < sphereRow20.shiftSquare C :=
  sphereRow20.checked_shift_pos 1 _ basis20 topology20 weights20 shifts20 words20

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
