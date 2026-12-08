module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1976
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1977
public import DistinctCycleLengths.V2K14GroupEvidence1978
public import DistinctCycleLengths.V2K14GroupEvidence1979
public import DistinctCycleLengths.V2K14GroupEvidence1980
public import DistinctCycleLengths.V2K14GroupEvidence1981
public import DistinctCycleLengths.V2K14GroupEvidence1982
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence1983

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1976 : RowHistogram (V2K14MovingAffine15.part7[0]) := by
  let r := V2K14MovingAffine15.part7[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1976.groups R1976.strict
  · rw [show r.sourceIndex = 2020 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1976.tape R1976.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1976.groups
      R1976.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1976.weights by decide +kernel]
        exact R1976.endpoints_ok) (sorted_of_strict _ R1976.strict)

theorem row1977 : RowHistogram (V2K14MovingAffine15.part7[1]) := by
  let r := V2K14MovingAffine15.part7[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1977.groups R1977.strict
  · rw [show r.sourceIndex = 2021 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1977.tape R1977.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1977.groups
      R1977.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1977.weights by decide +kernel]
        exact R1977.endpoints_ok) (sorted_of_strict _ R1977.strict)

theorem row1978 : RowHistogram (V2K14MovingAffine15.part7[2]) := by
  let r := V2K14MovingAffine15.part7[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1978.groups R1978.strict
  · rw [show r.sourceIndex = 2022 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1978.tape R1978.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1978.groups
      R1978.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1978.weights by decide +kernel]
        exact R1978.endpoints_ok) (sorted_of_strict _ R1978.strict)

theorem row1979 : RowHistogram (V2K14MovingAffine15.part7[3]) := by
  let r := V2K14MovingAffine15.part7[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1979.groups R1979.strict
  · rw [show r.sourceIndex = 2023 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1979.tape R1979.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1979.groups
      R1979.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1979.weights by decide +kernel]
        exact R1979.endpoints_ok) (sorted_of_strict _ R1979.strict)

theorem row1980 : RowHistogram (V2K14MovingAffine15.part7[4]) := by
  let r := V2K14MovingAffine15.part7[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1980.groups R1980.strict
  · rw [show r.sourceIndex = 2024 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1980.tape R1980.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1980.groups
      R1980.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1980.weights by decide +kernel]
        exact R1980.endpoints_ok) (sorted_of_strict _ R1980.strict)

theorem row1981 : RowHistogram (V2K14MovingAffine15.part7[5]) := by
  let r := V2K14MovingAffine15.part7[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1981.groups R1981.strict
  · rw [show r.sourceIndex = 2025 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1981.tape R1981.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1981.groups
      R1981.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1981.weights by decide +kernel]
        exact R1981.endpoints_ok) (sorted_of_strict _ R1981.strict)

theorem row1982 : RowHistogram (V2K14MovingAffine15.part7[6]) := by
  let r := V2K14MovingAffine15.part7[6]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1982.groups R1982.strict
  · rw [show r.sourceIndex = 2026 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1982.tape R1982.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1982.groups
      R1982.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1982.weights by decide +kernel]
        exact R1982.endpoints_ok) (sorted_of_strict _ R1982.strict)

theorem row1983 : RowHistogram (V2K14MovingAffine15.part7[7]) := by
  let r := V2K14MovingAffine15.part7[7]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1983.groups R1983.strict
  · rw [show r.sourceIndex = 2027 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1983.tape R1983.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1983.groups
      R1983.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1983.weights by decide +kernel]
        exact R1983.endpoints_ok) (sorted_of_strict _ R1983.strict)

theorem V2K14GroupRows247_covered : ∀ r ∈ V2K14MovingAffine15.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1976
  · exact row1977
  · exact row1978
  · exact row1979
  · exact row1980
  · exact row1981
  · exact row1982
  · exact row1983

end DistinctCycleLengths.V2K14Moving.GroupChecks
