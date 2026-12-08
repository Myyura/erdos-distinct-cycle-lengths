module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def basis25 : List (Fin sphereRow25.base.edges × ℕ) := [(⟨15, by decide⟩, 33067), (⟨16, by decide⟩, 65555), (⟨17, by decide⟩, 131352), (⟨18, by decide⟩, 264781), (⟨19, by decide⟩, 525478), (⟨20, by decide⟩, 1058347), (⟨21, by decide⟩, 2101440), (⟨22, by decide⟩, 4216832), (⟨23, by decide⟩, 8415821)]
private def weights25 : List ℤ := [-5, 7, -2, 7, 1, -11, 1, 1, -5, -2, 0, -1, 0, 1, 0, 13, 1, 1, 1, 7, -5, 0, 3, 0]
private theorem topology25 : basisOK sphereRow25 [17970, 2116, 45448, 17936, 32, 2112, 45184, 256, 512, 17408, 2048, 36864, 8192, 16384, 32768] basis25 := by decide +kernel
private theorem shifts25 : List.ofFn (sphereRow25.hashCoord 1) = weights25 := by decide +kernel
private theorem words25 : visitWords weights25 [33067, 65555, 131352, 264781, 525478, 1058347, 2101440, 4216832, 8415821] 0 = true := by
  iterate 3 all_goals apply visit_cons
  all_goals decide +kernel

theorem positive25 : ∀ C ∈ Mesh.cycles sphereRow25.base.graph, 0 < sphereRow25.shiftSquare C :=
  sphereRow25.checked_shift_pos 1 _ basis25 topology25 weights25 shifts25 words25

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
