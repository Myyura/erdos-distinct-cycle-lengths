module
public import DistinctCycleLengths.V2K14FixedProducts
public import DistinctCycleLengths.V2K14FixedTilt
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Every cycle on the six product charts and the tilted sphere has
a nonzero resultant shift. The checks include all binary circulations. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.ProductRow.Data
open SphereRow
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def asShifts (r : ProductRow) : SphereRow := ⟨r.base,r.shape.dim,r.shifts⟩

abbrev pseudo00 : SphereRow := asShifts productRow00

private def basis00 : List (Fin pseudo00.base.edges × ℕ) := [(⟨3, by decide⟩, 11), (⟨4, by decide⟩, 21), (⟨5, by decide⟩, 38)]
private def weights00 : List ℤ := [-45, -8, -124, -27, -59, 15]
private theorem topology00 : basisOK pseudo00 [2, 4, 8] basis00 := by decide +kernel
private theorem shifts00 : List.ofFn (pseudo00.hashCoord 1) = weights00 := by decide +kernel
private theorem words00 : visitWords weights00 [11, 21, 38] 0 = true := by decide +kernel

theorem positive00 : ∀ C ∈ Mesh.cycles pseudo00.base.graph, 0 < pseudo00.shiftSquare C :=
  pseudo00.checked_shift_pos 1 _ basis00 topology00 weights00 shifts00 words00

abbrev pseudo01 : SphereRow := asShifts productRow01

theorem positive01 : ∀ C ∈ Mesh.cycles pseudo01.base.graph, 0 < pseudo01.shiftSquare C :=
  pseudo01.positive_hash 0 (by decide +kernel)

abbrev pseudo02 : SphereRow := asShifts productRow02

private def basis02 : List (Fin pseudo02.base.edges × ℕ) := [(⟨9, by decide⟩, 555), (⟨10, by decide⟩, 1045), (⟨11, by decide⟩, 2118), (⟨12, by decide⟩, 4248), (⟨13, by decide⟩, 8619), (⟨14, by decide⟩, 16736)]
private def weights02 : List ℤ := [-46, -100, -71, 58, 3, 76, 54, -105, 194, 103, -38, -73, -142, -47, 76]
private theorem topology02 : basisOK pseudo02 [306, 708, 8, 272, 32, 576, 128, 256, 512] basis02 := by decide +kernel
private theorem shifts02 : List.ofFn (pseudo02.hashCoord 1) = weights02 := by decide +kernel
private theorem words02 : visitWords weights02 [555, 1045, 2118, 4248, 8619, 16736] 0 = true := by decide +kernel

theorem positive02 : ∀ C ∈ Mesh.cycles pseudo02.base.graph, 0 < pseudo02.shiftSquare C :=
  pseudo02.checked_shift_pos 1 _ basis02 topology02 weights02 shifts02 words02

abbrev pseudo03 : SphereRow := asShifts productRow03

theorem positive03 : ∀ C ∈ Mesh.cycles pseudo03.base.graph, 0 < pseudo03.shiftSquare C :=
  pseudo03.positive_hash 0 (by decide +kernel)

abbrev pseudo04 : SphereRow := asShifts productRow04

private def basis04 : List (Fin pseudo04.base.edges × ℕ) := [(⟨5, by decide⟩, 43), (⟨6, by decide⟩, 70), (⟨7, by decide⟩, 152), (⟨8, by decide⟩, 277)]
private def weights04 : List ℤ := [16, 115, 119, 76, 84, -63, 85, 99, -67]
private theorem topology04 : basisOK pseudo04 [50, 4, 8, 16, 32] basis04 := by decide +kernel
private theorem shifts04 : List.ofFn (pseudo04.hashCoord 1) = weights04 := by decide +kernel
private theorem words04 : visitWords weights04 [43, 70, 152, 277] 0 = true := by decide +kernel

theorem positive04 : ∀ C ∈ Mesh.cycles pseudo04.base.graph, 0 < pseudo04.shiftSquare C :=
  pseudo04.checked_shift_pos 1 _ basis04 topology04 weights04 shifts04 words04

abbrev pseudo05 : SphereRow := asShifts productRow05

private def basis05 : List (Fin pseudo05.base.edges × ℕ) := [(⟨5, by decide⟩, 43), (⟨6, by decide⟩, 83), (⟨7, by decide⟩, 141), (⟨8, by decide⟩, 277)]
private def weights05 : List ℤ := [9914444, 48017460, 41735916, -7683017, 27534298, 2131263, -25508118, 25119271, 992122]
private theorem topology05 : basisOK pseudo05 [50, 4, 8, 16, 32] basis05 := by decide +kernel
private theorem shifts05 : List.ofFn (pseudo05.hashCoord 1) = weights05 := by decide +kernel
private theorem words05 : visitWords weights05 [43, 83, 141, 277] 0 = true := by decide +kernel

theorem positive05 : ∀ C ∈ Mesh.cycles pseudo05.base.graph, 0 < pseudo05.shiftSquare C :=
  pseudo05.checked_shift_pos 1 _ basis05 topology05 weights05 shifts05 words05

abbrev pseudo06 : SphereRow := tiltedRow.sphere

private def basis06 : List (Fin pseudo06.base.edges × ℕ) := [(⟨19, by decide⟩, 823885), (⟨20, by decide⟩, 1213976), (⟨21, by decide⟩, 2165811), (⟨22, by decide⟩, 4277528), (⟨23, by decide⟩, 8388941), (⟨24, by decide⟩, 16787622), (⟨25, by decide⟩, 33829056), (⟨26, by decide⟩, 67108883), (⟨27, by decide⟩, 134366488), (⟨28, by decide⟩, 268440141), (⟨29, by decide⟩, 536871078)]
private def weights06 : List ℤ := [5810, -117666, 65233, 53616, -113675, 184358, 55001, -93620, -42714, 73195, 155495, 181699, -60658, -35884, 464177, 50237, 444641, 210022, 82510, -83674, -333287, 683133, 733573, 70252, 56508, 63061, 159207, 502482, -35186, -44254]
private theorem topology06 : basisOK pseudo06 [495154, 4164, 549256, 99856, 395296, 4160, 532608, 16640, 33280, 66560, 395264, 4096, 532480, 16384, 32768, 65536, 131072, 262144, 524288] basis06 := by decide +kernel
private theorem shifts06 : List.ofFn (pseudo06.hashCoord 1) = weights06 := by decide +kernel
private theorem words06 : visitWords weights06 [823885, 1213976, 2165811, 4277528, 8388941, 16787622, 33829056, 67108883, 134366488, 268440141, 536871078] 0 = true := by
  iterate 5 all_goals apply visit_cons
  all_goals decide +kernel

theorem positive06 : ∀ C ∈ Mesh.cycles pseudo06.base.graph, 0 < pseudo06.shiftSquare C :=
  pseudo06.checked_shift_pos 1 _ basis06 topology06 weights06 shifts06 words06

theorem tilted_nonzero (C) (h : C ∈ Mesh.cycles tiltedRow.base.graph) :
    0 < tiltedRow.sphere.shiftSquare C := positive06 C h

theorem products_nonzero (r : ProductRow) (hr : r ∈ productRows) (C)
    (hc : C ∈ Mesh.cycles r.base.graph) : 0 < (asShifts r).shiftSquare C := by
  simp only [productRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact positive00 C hc
  · exact positive01 C hc
  · exact positive02 C hc
  · exact positive03 C hc
  · exact positive04 C hc
  · exact positive05 C hc

end DistinctCycleLengths.V2K14Fixed.ProductRow.Data
