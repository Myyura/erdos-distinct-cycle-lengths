module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1728
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence1729
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1730
public import DistinctCycleLengths.V2K14GroupEvidence1731
public import DistinctCycleLengths.V2K14GroupEvidence1732
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence1733
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1734
public import DistinctCycleLengths.V2K14GroupEvidence1735
public import DistinctCycleLengths.V2K14LargeTape278

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1728 : RowHistogram (V2K14MovingAffine13.part8[0]) := by
  let r := V2K14MovingAffine13.part8[0]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1728.groups R1728.strict
  · rw [show r.sourceIndex = 1772 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1728.tape R1728.word (explicit_masks _) R1728.groups
      R1728.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1728.weights by decide +kernel]
        exact R1728.endpoints_ok) (sorted_of_strict _ R1728.strict)

theorem row1729 : RowHistogram (V2K14MovingAffine13.part8[1]) := by
  let r := V2K14MovingAffine13.part8[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1729.groups R1729.strict
  · rw [show r.sourceIndex = 1773 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1729.tape R1729.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1729.groups
      R1729.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1729.weights by decide +kernel]
        exact R1729.endpoints_ok) (sorted_of_strict _ R1729.strict)

theorem row1730 : RowHistogram (V2K14MovingAffine13.part8[2]) := by
  let r := V2K14MovingAffine13.part8[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1730.groups R1730.strict
  · rw [show r.sourceIndex = 1774 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1730.tape R1730.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1730.groups
      R1730.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1730.weights by decide +kernel]
        exact R1730.endpoints_ok) (sorted_of_strict _ R1730.strict)

theorem row1731 : RowHistogram (V2K14MovingAffine13.part8[3]) := by
  let r := V2K14MovingAffine13.part8[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1731.groups R1731.strict
  · rw [show r.sourceIndex = 1775 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1731.tape R1731.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1731.groups
      R1731.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1731.weights by decide +kernel]
        exact R1731.endpoints_ok) (sorted_of_strict _ R1731.strict)

theorem row1732 : RowHistogram (V2K14MovingAffine13.part8[4]) := by
  let r := V2K14MovingAffine13.part8[4]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1732.groups R1732.strict
  · rw [show r.sourceIndex = 1776 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1732.tape R1732.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1732.groups
      R1732.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1732.weights by decide +kernel]
        exact R1732.endpoints_ok) (sorted_of_strict _ R1732.strict)

theorem row1733 : RowHistogram (V2K14MovingAffine13.part8[5]) := by
  let r := V2K14MovingAffine13.part8[5]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1733.groups R1733.strict
  · rw [show r.sourceIndex = 1777 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1733.tape R1733.word (explicit_masks _) R1733.groups
      R1733.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1733.weights by decide +kernel]
        exact R1733.endpoints_ok) (sorted_of_strict _ R1733.strict)

theorem row1734 : RowHistogram (V2K14MovingAffine13.part8[6]) := by
  let r := V2K14MovingAffine13.part8[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1734.groups R1734.strict
  · rw [show r.sourceIndex = 1778 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1734.tape R1734.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1734.groups
      R1734.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1734.weights by decide +kernel]
        exact R1734.endpoints_ok) (sorted_of_strict _ R1734.strict)

theorem row1735 : RowHistogram (V2K14MovingAffine13.part8[7]) := by
  let r := V2K14MovingAffine13.part8[7]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1735.groups R1735.strict
  · rw [show r.sourceIndex = 1779 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1735.tape R1735.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1735.groups
      R1735.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1735.weights by decide +kernel]
        exact R1735.endpoints_ok) (sorted_of_strict _ R1735.strict)

theorem V2K14GroupRows216_covered : ∀ r ∈ V2K14MovingAffine13.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1728
  · exact row1729
  · exact row1730
  · exact row1731
  · exact row1732
  · exact row1733
  · exact row1734
  · exact row1735

end DistinctCycleLengths.V2K14Moving.GroupChecks
