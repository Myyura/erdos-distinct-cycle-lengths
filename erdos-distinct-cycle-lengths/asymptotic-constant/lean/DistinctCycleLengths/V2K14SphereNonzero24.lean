module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def basis24 : List (Fin sphereRow24.base.edges × ℕ) := [(⟨19, by decide⟩, 525848), (⟨20, by decide⟩, 1184299), (⟨21, by decide⟩, 2492952), (⟨22, by decide⟩, 4206688), (⟨23, by decide⟩, 8388651), (⟨24, by decide⟩, 16811157), (⟨25, by decide⟩, 33835157), (⟨26, by decide⟩, 67191168), (⟨27, by decide⟩, 134291782), (⟨28, by decide⟩, 268435782), (⟨29, by decide⟩, 536905877)]
private def weights24 : List ℤ := [-147132, 213444, 248328, 52830, 186273, 322443, 329922, -389664, -346131, -37107, -19629, -179181, -345429, 208260, -406260, -318888, -244017, 31788, 364068, 229860, 1640610, -16398, -18927, -134136, 175833, -113904, -197748, 89298, 302868, -57186]
private theorem topology24 : basisOK sphereRow24 [793650, 24772, 230152, 263184, 530464, 8256, 16512, 98560, 131584, 263168, 2048, 528384, 8192, 16384, 32768, 65536, 131072, 262144, 524288] basis24 := by decide +kernel
private theorem shifts24 : List.ofFn (sphereRow24.hashCoord 1) = weights24 := by decide +kernel
private theorem words24 : visitWords weights24 [525848, 1184299, 2492952, 4206688, 8388651, 16811157, 33835157, 67191168, 134291782, 268435782, 536905877] 0 = true := by
  iterate 5 all_goals apply visit_cons
  all_goals decide +kernel

theorem positive24 : ∀ C ∈ Mesh.cycles sphereRow24.base.graph, 0 < sphereRow24.shiftSquare C :=
  sphereRow24.checked_shift_pos 1 _ basis24 topology24 weights24 shifts24 words24

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
