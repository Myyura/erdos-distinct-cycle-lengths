module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def basis00 : List (Fin sphereRow00.base.edges × ℕ) := [(⟨9, by decide⟩, 555), (⟨10, by decide⟩, 1045), (⟨11, by decide⟩, 2118), (⟨12, by decide⟩, 4248), (⟨13, by decide⟩, 8619), (⟨14, by decide⟩, 16736)]
private def weights00 : List ℤ := [-97872, -63853, -4749, -122695, 117592, 129656, 74091, 25388, -139212, 87395, 65885, -75753, -104442, 154976, -31017]
private theorem topology00 : basisOK sphereRow00 [306, 708, 8, 272, 32, 576, 128, 256, 512] basis00 := by decide +kernel
private theorem shifts00 : List.ofFn (sphereRow00.hashCoord 1) = weights00 := by decide +kernel
private theorem words00 : visitWords weights00 [555, 1045, 2118, 4248, 8619, 16736] 0 = true := by decide +kernel

theorem positive00 : ∀ C ∈ Mesh.cycles sphereRow00.base.graph, 0 < sphereRow00.shiftSquare C :=
  sphereRow00.checked_shift_pos 1 _ basis00 topology00 weights00 shifts00 words00

private def basis01 : List (Fin sphereRow01.base.edges × ℕ) := [(⟨9, by decide⟩, 523), (⟨10, by decide⟩, 1195), (⟨11, by decide⟩, 2150), (⟨12, by decide⟩, 4504), (⟨13, by decide⟩, 8533), (⟨14, by decide⟩, 16405)]
private def weights01 : List ℤ := [-52307, -19900, 24202, 79557, 25396, 39540, -162390, -13625, -50746, 74367, -120683, 144746, -35422, 157238, -43571]
private theorem topology01 : basisOK sphereRow01 [818, 68, 136, 272, 544, 64, 128, 256, 512] basis01 := by decide +kernel
private theorem shifts01 : List.ofFn (sphereRow01.hashCoord 1) = weights01 := by decide +kernel
private theorem words01 : visitWords weights01 [523, 1195, 2150, 4504, 8533, 16405] 0 = true := by decide +kernel

theorem positive01 : ∀ C ∈ Mesh.cycles sphereRow01.base.graph, 0 < sphereRow01.shiftSquare C :=
  sphereRow01.checked_shift_pos 1 _ basis01 topology01 weights01 shifts01 words01

private def basis02 : List (Fin sphereRow02.base.edges × ℕ) := [(⟨9, by decide⟩, 555), (⟨10, by decide⟩, 1045), (⟨11, by decide⟩, 2118), (⟨12, by decide⟩, 4248), (⟨13, by decide⟩, 8619), (⟨14, by decide⟩, 16736)]
private def weights02 : List ℤ := [-43084, 155648, 88991, -148701, 58773, 124387, -250578, 136487, -9344, -72315, -79778, -29038, 18713, -68585, 138305]
private theorem topology02 : basisOK sphereRow02 [306, 708, 8, 272, 32, 576, 128, 256, 512] basis02 := by decide +kernel
private theorem shifts02 : List.ofFn (sphereRow02.hashCoord 1) = weights02 := by decide +kernel
private theorem words02 : visitWords weights02 [555, 1045, 2118, 4248, 8619, 16736] 0 = true := by decide +kernel

theorem positive02 : ∀ C ∈ Mesh.cycles sphereRow02.base.graph, 0 < sphereRow02.shiftSquare C :=
  sphereRow02.checked_shift_pos 1 _ basis02 topology02 weights02 shifts02 words02

private def basis03 : List (Fin sphereRow03.base.edges × ℕ) := [(⟨9, by decide⟩, 555), (⟨10, by decide⟩, 1045), (⟨11, by decide⟩, 2118), (⟨12, by decide⟩, 4248), (⟨13, by decide⟩, 8619), (⟨14, by decide⟩, 16736)]
private def weights03 : List ℤ := [77499, -67131, 29398, -50096, -155914, 60571, 6998, 93529, -96427, -39498, -42793, -98853, 109034, -29789, 70250]
private theorem topology03 : basisOK sphereRow03 [306, 708, 8, 272, 32, 576, 128, 256, 512] basis03 := by decide +kernel
private theorem shifts03 : List.ofFn (sphereRow03.hashCoord 1) = weights03 := by decide +kernel
private theorem words03 : visitWords weights03 [555, 1045, 2118, 4248, 8619, 16736] 0 = true := by decide +kernel

theorem positive03 : ∀ C ∈ Mesh.cycles sphereRow03.base.graph, 0 < sphereRow03.shiftSquare C :=
  sphereRow03.checked_shift_pos 1 _ basis03 topology03 weights03 shifts03 words03

private def basis04 : List (Fin sphereRow04.base.edges × ℕ) := [(⟨7, by decide⟩, 139), (⟨8, by decide⟩, 277), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1112), (⟨11, by decide⟩, 2155)]
private def weights04 : List ℤ := [-21991, -60087, 85202, 4461, -104211, -102533, 79160, 20188, 10127, 46235, -44996, -109026]
private theorem topology04 : basisOK sphereRow04 [178, 68, 8, 144, 32, 64, 128] basis04 := by decide +kernel
private theorem shifts04 : List.ofFn (sphereRow04.hashCoord 1) = weights04 := by decide +kernel
private theorem words04 : visitWords weights04 [139, 277, 550, 1112, 2155] 0 = true := by decide +kernel

theorem positive04 : ∀ C ∈ Mesh.cycles sphereRow04.base.graph, 0 < sphereRow04.shiftSquare C :=
  sphereRow04.checked_shift_pos 1 _ basis04 topology04 weights04 shifts04 words04

private def basis05 : List (Fin sphereRow05.base.edges × ℕ) := [(⟨5, by decide⟩, 43), (⟨6, by decide⟩, 70), (⟨7, by decide⟩, 152), (⟨8, by decide⟩, 277)]
private def weights05 : List ℤ := [-160649, 175596, -102183, -174096, 119069, -133136, -43837, 72385, 58633]
private theorem topology05 : basisOK sphereRow05 [50, 4, 8, 16, 32] basis05 := by decide +kernel
private theorem shifts05 : List.ofFn (sphereRow05.hashCoord 1) = weights05 := by decide +kernel
private theorem words05 : visitWords weights05 [43, 70, 152, 277] 0 = true := by decide +kernel

theorem positive05 : ∀ C ∈ Mesh.cycles sphereRow05.base.graph, 0 < sphereRow05.shiftSquare C :=
  sphereRow05.checked_shift_pos 1 _ basis05 topology05 weights05 shifts05 words05

private def basis06 : List (Fin sphereRow06.base.edges × ℕ) := [(⟨7, by decide⟩, 139), (⟨8, by decide⟩, 277), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1112), (⟨11, by decide⟩, 2155)]
private def weights06 : List ℤ := [19458, 9299, -3380, 41428, -78071, 59414, 28809, 134863, 3515, 19892, -90508, -5870]
private theorem topology06 : basisOK sphereRow06 [178, 68, 8, 144, 32, 64, 128] basis06 := by decide +kernel
private theorem shifts06 : List.ofFn (sphereRow06.hashCoord 1) = weights06 := by decide +kernel
private theorem words06 : visitWords weights06 [139, 277, 550, 1112, 2155] 0 = true := by decide +kernel

theorem positive06 : ∀ C ∈ Mesh.cycles sphereRow06.base.graph, 0 < sphereRow06.shiftSquare C :=
  sphereRow06.checked_shift_pos 1 _ basis06 topology06 weights06 shifts06 words06

private def basis07 : List (Fin sphereRow07.base.edges × ℕ) := [(⟨7, by decide⟩, 139), (⟨8, by decide⟩, 277), (⟨9, by decide⟩, 550), (⟨10, by decide⟩, 1112), (⟨11, by decide⟩, 2155)]
private def weights07 : List ℤ := [-270679, -21360, 40111, 51217, 44699, -151585, 85474, 33895, -23207, 223772, -182036, 88373]
private theorem topology07 : basisOK sphereRow07 [178, 68, 8, 144, 32, 64, 128] basis07 := by decide +kernel
private theorem shifts07 : List.ofFn (sphereRow07.hashCoord 1) = weights07 := by decide +kernel
private theorem words07 : visitWords weights07 [139, 277, 550, 1112, 2155] 0 = true := by decide +kernel

theorem positive07 : ∀ C ∈ Mesh.cycles sphereRow07.base.graph, 0 < sphereRow07.shiftSquare C :=
  sphereRow07.checked_shift_pos 1 _ basis07 topology07 weights07 shifts07 words07

theorem positive08 : ∀ C ∈ Mesh.cycles sphereRow08.base.graph, 0 < sphereRow08.shiftSquare C :=
  sphereRow08.positive_hash 0 (by decide +kernel)

private def basis09 : List (Fin sphereRow09.base.edges × ℕ) := [(⟨5, by decide⟩, 43), (⟨6, by decide⟩, 70), (⟨7, by decide⟩, 152), (⟨8, by decide⟩, 277)]
private def weights09 : List ℤ := [-33972, -117598, -109599, 251287, 63286, 89597, 67158, -318060, -13128]
private theorem topology09 : basisOK sphereRow09 [50, 4, 8, 16, 32] basis09 := by decide +kernel
private theorem shifts09 : List.ofFn (sphereRow09.hashCoord 1) = weights09 := by decide +kernel
private theorem words09 : visitWords weights09 [43, 70, 152, 277] 0 = true := by decide +kernel

theorem positive09 : ∀ C ∈ Mesh.cycles sphereRow09.base.graph, 0 < sphereRow09.shiftSquare C :=
  sphereRow09.checked_shift_pos 1 _ basis09 topology09 weights09 shifts09 words09

end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
