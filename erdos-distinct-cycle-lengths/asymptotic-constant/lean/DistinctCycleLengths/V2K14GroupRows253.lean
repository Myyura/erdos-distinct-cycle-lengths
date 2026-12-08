module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2024
public import DistinctCycleLengths.V2K14LargeTape328
public import DistinctCycleLengths.V2K14GroupEvidence2025
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2026
public import DistinctCycleLengths.V2K14GroupEvidence2027
public import DistinctCycleLengths.V2K14LargeTape320
public import DistinctCycleLengths.V2K14GroupEvidence2028
public import DistinctCycleLengths.V2K14GroupEvidence2029
public import DistinctCycleLengths.V2K14GroupEvidence2030
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence2031

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2024 : RowHistogram (V2K14MovingAffine15.part13[0]) := by
  let r := V2K14MovingAffine15.part13[0]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2024.groups R2024.strict
  · rw [show r.sourceIndex = 2068 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2024.tape R2024.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2024.groups
      R2024.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2024.weights by decide +kernel]
        exact R2024.endpoints_ok) (sorted_of_strict _ R2024.strict)

theorem row2025 : RowHistogram (V2K14MovingAffine15.part13[1]) := by
  let r := V2K14MovingAffine15.part13[1]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2025.groups R2025.strict
  · rw [show r.sourceIndex = 2069 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2025.tape R2025.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2025.groups
      R2025.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2025.weights by decide +kernel]
        exact R2025.endpoints_ok) (sorted_of_strict _ R2025.strict)

theorem row2026 : RowHistogram (V2K14MovingAffine15.part13[2]) := by
  let r := V2K14MovingAffine15.part13[2]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2026.groups R2026.strict
  · rw [show r.sourceIndex = 2070 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2026.tape R2026.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2026.groups
      R2026.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2026.weights by decide +kernel]
        exact R2026.endpoints_ok) (sorted_of_strict _ R2026.strict)

theorem row2027 : RowHistogram (V2K14MovingAffine15.part13[3]) := by
  let r := V2K14MovingAffine15.part13[3]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2027.groups R2027.strict
  · rw [show r.sourceIndex = 2071 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2027.tape R2027.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2027.groups
      R2027.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2027.weights by decide +kernel]
        exact R2027.endpoints_ok) (sorted_of_strict _ R2027.strict)

theorem row2028 : RowHistogram (V2K14MovingAffine15.part13[4]) := by
  let r := V2K14MovingAffine15.part13[4]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2028.groups R2028.strict
  · rw [show r.sourceIndex = 2072 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2028.tape R2028.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2028.groups
      R2028.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2028.weights by decide +kernel]
        exact R2028.endpoints_ok) (sorted_of_strict _ R2028.strict)

theorem row2029 : RowHistogram (V2K14MovingAffine15.part13[5]) := by
  let r := V2K14MovingAffine15.part13[5]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2029.groups R2029.strict
  · rw [show r.sourceIndex = 2073 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2029.tape R2029.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2029.groups
      R2029.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2029.weights by decide +kernel]
        exact R2029.endpoints_ok) (sorted_of_strict _ R2029.strict)

theorem row2030 : RowHistogram (V2K14MovingAffine15.part13[6]) := by
  let r := V2K14MovingAffine15.part13[6]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2030.groups R2030.strict
  · rw [show r.sourceIndex = 2074 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2030.tape R2030.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2030.groups
      R2030.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2030.weights by decide +kernel]
        exact R2030.endpoints_ok) (sorted_of_strict _ R2030.strict)

theorem row2031 : RowHistogram (V2K14MovingAffine15.part13[7]) := by
  let r := V2K14MovingAffine15.part13[7]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2031.groups R2031.strict
  · rw [show r.sourceIndex = 2075 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2031.tape R2031.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2031.groups
      R2031.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2031.weights by decide +kernel]
        exact R2031.endpoints_ok) (sorted_of_strict _ R2031.strict)

theorem V2K14GroupRows253_covered : ∀ r ∈ V2K14MovingAffine15.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2024
  · exact row2025
  · exact row2026
  · exact row2027
  · exact row2028
  · exact row2029
  · exact row2030
  · exact row2031

end DistinctCycleLengths.V2K14Moving.GroupChecks
