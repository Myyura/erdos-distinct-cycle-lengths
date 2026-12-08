module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def basis10 : List (Fin sphereRow10.base.edges × ℕ) := [(⟨7, by decide⟩, 139), (⟨8, by decide⟩, 363), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1112), (⟨11, by decide⟩, 2069)]
private def weights10 : List ℤ := [2723, 17217, 156303, 99470, -29796, 7415, -83045, -63004, 208144, -72661, -53972, -76644]
private theorem topology10 : basisOK sphereRow10 [178, 68, 8, 144, 32, 64, 128] basis10 := by decide +kernel
private theorem shifts10 : List.ofFn (sphereRow10.hashCoord 1) = weights10 := by decide +kernel
private theorem words10 : visitWords weights10 [139, 363, 550, 1112, 2069] 0 = true := by decide +kernel

theorem positive10 : ∀ C ∈ Mesh.cycles sphereRow10.base.graph, 0 < sphereRow10.shiftSquare C :=
  sphereRow10.checked_shift_pos 1 _ basis10 topology10 weights10 shifts10 words10

private def basis11 : List (Fin sphereRow11.base.edges × ℕ) := [(⟨7, by decide⟩, 171), (⟨8, by decide⟩, 333), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1043), (⟨11, by decide⟩, 2133)]
private def weights11 : List ℤ := [876, -10150, -947, 9912, -25611, -5428, 9575, -22856, 13597, -31955, 18383, -25000]
private theorem topology11 : basisOK sphereRow11 [50, 68, 136, 16, 32, 64, 128] basis11 := by decide +kernel
private theorem shifts11 : List.ofFn (sphereRow11.hashCoord 1) = weights11 := by decide +kernel
private theorem words11 : visitWords weights11 [171, 333, 550, 1043, 2133] 0 = true := by decide +kernel

theorem positive11 : ∀ C ∈ Mesh.cycles sphereRow11.base.graph, 0 < sphereRow11.shiftSquare C :=
  sphereRow11.checked_shift_pos 1 _ basis11 topology11 weights11 shifts11 words11

private def basis12 : List (Fin sphereRow12.base.edges × ℕ) := [(⟨7, by decide⟩, 139), (⟨8, by decide⟩, 277), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1112), (⟨11, by decide⟩, 2155)]
private def weights12 : List ℤ := [17906, -6146, -7799, 34842, 18002, 52150, -3711, 9013, -27283, 1401, -12146, -7374]
private theorem topology12 : basisOK sphereRow12 [178, 68, 8, 144, 32, 64, 128] basis12 := by decide +kernel
private theorem shifts12 : List.ofFn (sphereRow12.hashCoord 1) = weights12 := by decide +kernel
private theorem words12 : visitWords weights12 [139, 277, 550, 1112, 2155] 0 = true := by decide +kernel

theorem positive12 : ∀ C ∈ Mesh.cycles sphereRow12.base.graph, 0 < sphereRow12.shiftSquare C :=
  sphereRow12.checked_shift_pos 1 _ basis12 topology12 weights12 shifts12 words12

private def basis13 : List (Fin sphereRow13.base.edges × ℕ) := [(⟨7, by decide⟩, 139), (⟨8, by decide⟩, 333), (⟨9, by decide⟩, 614), (⟨10, by decide⟩, 1075), (⟨11, by decide⟩, 2069)]
private def weights13 : List ℤ := [-7678, 38986, 50071, 25984, 17825, 17473, 54110, -56323, 644, 20159, 48496, -98793]
private theorem topology13 : basisOK sphereRow13 [50, 68, 136, 16, 32, 64, 128] basis13 := by decide +kernel
private theorem shifts13 : List.ofFn (sphereRow13.hashCoord 1) = weights13 := by decide +kernel
private theorem words13 : visitWords weights13 [139, 333, 614, 1075, 2069] 0 = true := by decide +kernel

theorem positive13 : ∀ C ∈ Mesh.cycles sphereRow13.base.graph, 0 < sphereRow13.shiftSquare C :=
  sphereRow13.checked_shift_pos 1 _ basis13 topology13 weights13 shifts13 words13

private def basis14 : List (Fin sphereRow14.base.edges × ℕ) := [(⟨9, by decide⟩, 555), (⟨10, by decide⟩, 1165), (⟨11, by decide⟩, 2342), (⟨12, by decide⟩, 4373), (⟨13, by decide⟩, 8275), (⟨14, by decide⟩, 16582)]
private def weights14 : List ℤ := [-48640, -133740, -7242, 53419, 7303, -34328, 50151, 14653, -50505, 107998, 19151, 48593, -61269, -103341, 30617]
private theorem topology14 : basisOK sphereRow14 [50, 196, 776, 16, 32, 64, 128, 256, 512] basis14 := by decide +kernel
private theorem shifts14 : List.ofFn (sphereRow14.hashCoord 1) = weights14 := by decide +kernel
private theorem words14 : visitWords weights14 [555, 1165, 2342, 4373, 8275, 16582] 0 = true := by decide +kernel

theorem positive14 : ∀ C ∈ Mesh.cycles sphereRow14.base.graph, 0 < sphereRow14.shiftSquare C :=
  sphereRow14.checked_shift_pos 1 _ basis14 topology14 weights14 shifts14 words14

private def basis15 : List (Fin sphereRow15.base.edges × ℕ) := [(⟨9, by decide⟩, 555), (⟨10, by decide⟩, 1165), (⟨11, by decide⟩, 2342), (⟨12, by decide⟩, 4373), (⟨13, by decide⟩, 8275), (⟨14, by decide⟩, 16582)]
private def weights15 : List ℤ := [56286, -128348, -47018, -72008, 83110, -17553, 157736, 49602, 79734, 58467, -42134, -8834, -108108, 53760, -104802]
private theorem topology15 : basisOK sphereRow15 [50, 196, 776, 16, 32, 64, 128, 256, 512] basis15 := by decide +kernel
private theorem shifts15 : List.ofFn (sphereRow15.hashCoord 1) = weights15 := by decide +kernel
private theorem words15 : visitWords weights15 [555, 1165, 2342, 4373, 8275, 16582] 0 = true := by decide +kernel

theorem positive15 : ∀ C ∈ Mesh.cycles sphereRow15.base.graph, 0 < sphereRow15.shiftSquare C :=
  sphereRow15.checked_shift_pos 1 _ basis15 topology15 weights15 shifts15 words15

private def basis16 : List (Fin sphereRow16.base.edges × ℕ) := [(⟨7, by decide⟩, 171), (⟨8, by decide⟩, 333), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1043), (⟨11, by decide⟩, 2133)]
private def weights16 : List ℤ := [37894, 104255, 32661, 23264, -8840, 33938, -48377, -12102, 91146, -47617, -92610, -43262]
private theorem topology16 : basisOK sphereRow16 [50, 68, 136, 16, 32, 64, 128] basis16 := by decide +kernel
private theorem shifts16 : List.ofFn (sphereRow16.hashCoord 1) = weights16 := by decide +kernel
private theorem words16 : visitWords weights16 [171, 333, 550, 1043, 2133] 0 = true := by decide +kernel

theorem positive16 : ∀ C ∈ Mesh.cycles sphereRow16.base.graph, 0 < sphereRow16.shiftSquare C :=
  sphereRow16.checked_shift_pos 1 _ basis16 topology16 weights16 shifts16 words16

private def basis17 : List (Fin sphereRow17.base.edges × ℕ) := [(⟨7, by decide⟩, 171), (⟨8, by decide⟩, 333), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1043), (⟨11, by decide⟩, 2133)]
private def weights17 : List ℤ := [-2279, -21892, -11176, -20440, -21273, -17011, 23635, -29604, -11206, 8088, 15799, 36343]
private theorem topology17 : basisOK sphereRow17 [50, 68, 136, 16, 32, 64, 128] basis17 := by decide +kernel
private theorem shifts17 : List.ofFn (sphereRow17.hashCoord 1) = weights17 := by decide +kernel
private theorem words17 : visitWords weights17 [171, 333, 550, 1043, 2133] 0 = true := by decide +kernel

theorem positive17 : ∀ C ∈ Mesh.cycles sphereRow17.base.graph, 0 < sphereRow17.shiftSquare C :=
  sphereRow17.checked_shift_pos 1 _ basis17 topology17 weights17 shifts17 words17

private def basis18 : List (Fin sphereRow18.base.edges × ℕ) := [(⟨3, by decide⟩, 11), (⟨4, by decide⟩, 21), (⟨5, by decide⟩, 38)]
private def weights18 : List ℤ := [1265885, 2743258, -356701, -2571348, -2500651, -570634]
private theorem topology18 : basisOK sphereRow18 [2, 4, 8] basis18 := by decide +kernel
private theorem shifts18 : List.ofFn (sphereRow18.hashCoord 1) = weights18 := by decide +kernel
private theorem words18 : visitWords weights18 [11, 21, 38] 0 = true := by decide +kernel

theorem positive18 : ∀ C ∈ Mesh.cycles sphereRow18.base.graph, 0 < sphereRow18.shiftSquare C :=
  sphereRow18.checked_shift_pos 1 _ basis18 topology18 weights18 shifts18 words18

theorem positive19 : ∀ C ∈ Mesh.cycles sphereRow19.base.graph, 0 < sphereRow19.shiftSquare C :=
  sphereRow19.positive_hash 3 (by decide +kernel)

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
