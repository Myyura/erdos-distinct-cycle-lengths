module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2072
public import DistinctCycleLengths.V2K14LargeTape224
public import DistinctCycleLengths.V2K14GroupEvidence2073
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2074
public import DistinctCycleLengths.V2K14GroupEvidence2075
public import DistinctCycleLengths.V2K14GroupEvidence2076
public import DistinctCycleLengths.V2K14GroupEvidence2077
public import DistinctCycleLengths.V2K14GroupEvidence2078
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence2079

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2072 : RowHistogram (V2K14MovingAffine16.part3[0]) := by
  let r := V2K14MovingAffine16.part3[0]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2072.groups R2072.strict
  · rw [show r.sourceIndex = 2116 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2072.tape R2072.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2072.groups
      R2072.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2072.weights by decide +kernel]
        exact R2072.endpoints_ok) (sorted_of_strict _ R2072.strict)

theorem row2073 : RowHistogram (V2K14MovingAffine16.part3[1]) := by
  let r := V2K14MovingAffine16.part3[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2073.groups R2073.strict
  · rw [show r.sourceIndex = 2117 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2073.tape R2073.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2073.groups
      R2073.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2073.weights by decide +kernel]
        exact R2073.endpoints_ok) (sorted_of_strict _ R2073.strict)

theorem row2074 : RowHistogram (V2K14MovingAffine16.part3[2]) := by
  let r := V2K14MovingAffine16.part3[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2074.groups R2074.strict
  · rw [show r.sourceIndex = 2118 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2074.tape R2074.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2074.groups
      R2074.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2074.weights by decide +kernel]
        exact R2074.endpoints_ok) (sorted_of_strict _ R2074.strict)

theorem row2075 : RowHistogram (V2K14MovingAffine16.part3[3]) := by
  let r := V2K14MovingAffine16.part3[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2075.groups R2075.strict
  · rw [show r.sourceIndex = 2119 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2075.tape R2075.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2075.groups
      R2075.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2075.weights by decide +kernel]
        exact R2075.endpoints_ok) (sorted_of_strict _ R2075.strict)

theorem row2076 : RowHistogram (V2K14MovingAffine16.part3[4]) := by
  let r := V2K14MovingAffine16.part3[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2076.groups R2076.strict
  · rw [show r.sourceIndex = 2120 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2076.tape R2076.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2076.groups
      R2076.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2076.weights by decide +kernel]
        exact R2076.endpoints_ok) (sorted_of_strict _ R2076.strict)

theorem row2077 : RowHistogram (V2K14MovingAffine16.part3[5]) := by
  let r := V2K14MovingAffine16.part3[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2077.groups R2077.strict
  · rw [show r.sourceIndex = 2121 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2077.tape R2077.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2077.groups
      R2077.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2077.weights by decide +kernel]
        exact R2077.endpoints_ok) (sorted_of_strict _ R2077.strict)

theorem row2078 : RowHistogram (V2K14MovingAffine16.part3[6]) := by
  let r := V2K14MovingAffine16.part3[6]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2078.groups R2078.strict
  · rw [show r.sourceIndex = 2122 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2078.tape R2078.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2078.groups
      R2078.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2078.weights by decide +kernel]
        exact R2078.endpoints_ok) (sorted_of_strict _ R2078.strict)

theorem row2079 : RowHistogram (V2K14MovingAffine16.part3[7]) := by
  let r := V2K14MovingAffine16.part3[7]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2079.groups R2079.strict
  · rw [show r.sourceIndex = 2123 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2079.tape R2079.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2079.groups
      R2079.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2079.weights by decide +kernel]
        exact R2079.endpoints_ok) (sorted_of_strict _ R2079.strict)

theorem V2K14GroupRows259_covered : ∀ r ∈ V2K14MovingAffine16.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2072
  · exact row2073
  · exact row2074
  · exact row2075
  · exact row2076
  · exact row2077
  · exact row2078
  · exact row2079

end DistinctCycleLengths.V2K14Moving.GroupChecks
