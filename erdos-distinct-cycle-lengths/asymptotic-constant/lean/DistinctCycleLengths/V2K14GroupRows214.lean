module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1712
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1713
public import DistinctCycleLengths.V2K14GroupEvidence1714
public import DistinctCycleLengths.V2K14GroupEvidence1715
public import DistinctCycleLengths.V2K14GroupEvidence1716
public import DistinctCycleLengths.V2K14GroupEvidence1717
public import DistinctCycleLengths.V2K14GroupEvidence1718
public import DistinctCycleLengths.V2K14GroupEvidence1719
public import DistinctCycleLengths.V2K14LargeTape213

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1712 : RowHistogram (V2K14MovingAffine13.part6[0]) := by
  let r := V2K14MovingAffine13.part6[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1712.groups R1712.strict
  · rw [show r.sourceIndex = 1756 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1712.tape R1712.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1712.groups
      R1712.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1712.weights by decide +kernel]
        exact R1712.endpoints_ok) (sorted_of_strict _ R1712.strict)

theorem row1713 : RowHistogram (V2K14MovingAffine13.part6[1]) := by
  let r := V2K14MovingAffine13.part6[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1713.groups R1713.strict
  · rw [show r.sourceIndex = 1757 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1713.tape R1713.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1713.groups
      R1713.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1713.weights by decide +kernel]
        exact R1713.endpoints_ok) (sorted_of_strict _ R1713.strict)

theorem row1714 : RowHistogram (V2K14MovingAffine13.part6[2]) := by
  let r := V2K14MovingAffine13.part6[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1714.groups R1714.strict
  · rw [show r.sourceIndex = 1758 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1714.tape R1714.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1714.groups
      R1714.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1714.weights by decide +kernel]
        exact R1714.endpoints_ok) (sorted_of_strict _ R1714.strict)

theorem row1715 : RowHistogram (V2K14MovingAffine13.part6[3]) := by
  let r := V2K14MovingAffine13.part6[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1715.groups R1715.strict
  · rw [show r.sourceIndex = 1759 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1715.tape R1715.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1715.groups
      R1715.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1715.weights by decide +kernel]
        exact R1715.endpoints_ok) (sorted_of_strict _ R1715.strict)

theorem row1716 : RowHistogram (V2K14MovingAffine13.part6[4]) := by
  let r := V2K14MovingAffine13.part6[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1716.groups R1716.strict
  · rw [show r.sourceIndex = 1760 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1716.tape R1716.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1716.groups
      R1716.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1716.weights by decide +kernel]
        exact R1716.endpoints_ok) (sorted_of_strict _ R1716.strict)

theorem row1717 : RowHistogram (V2K14MovingAffine13.part6[5]) := by
  let r := V2K14MovingAffine13.part6[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1717.groups R1717.strict
  · rw [show r.sourceIndex = 1761 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1717.tape R1717.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1717.groups
      R1717.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1717.weights by decide +kernel]
        exact R1717.endpoints_ok) (sorted_of_strict _ R1717.strict)

theorem row1718 : RowHistogram (V2K14MovingAffine13.part6[6]) := by
  let r := V2K14MovingAffine13.part6[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1718.groups R1718.strict
  · rw [show r.sourceIndex = 1762 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1718.tape R1718.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1718.groups
      R1718.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1718.weights by decide +kernel]
        exact R1718.endpoints_ok) (sorted_of_strict _ R1718.strict)

theorem row1719 : RowHistogram (V2K14MovingAffine13.part6[7]) := by
  let r := V2K14MovingAffine13.part6[7]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1719.groups R1719.strict
  · rw [show r.sourceIndex = 1763 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1719.tape R1719.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1719.groups
      R1719.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1719.weights by decide +kernel]
        exact R1719.endpoints_ok) (sorted_of_strict _ R1719.strict)

theorem V2K14GroupRows214_covered : ∀ r ∈ V2K14MovingAffine13.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1712
  · exact row1713
  · exact row1714
  · exact row1715
  · exact row1716
  · exact row1717
  · exact row1718
  · exact row1719

end DistinctCycleLengths.V2K14Moving.GroupChecks
