module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2000
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence2001
public import DistinctCycleLengths.V2K14GroupEvidence2002
public import DistinctCycleLengths.V2K14GroupEvidence2003
public import DistinctCycleLengths.V2K14GroupEvidence2004
public import DistinctCycleLengths.V2K14GroupEvidence2005
public import DistinctCycleLengths.V2K14GroupEvidence2006
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2007

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2000 : RowHistogram (V2K14MovingAffine15.part10[0]) := by
  let r := V2K14MovingAffine15.part10[0]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2000.groups R2000.strict
  · rw [show r.sourceIndex = 2044 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2000.tape R2000.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2000.groups
      R2000.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2000.weights by decide +kernel]
        exact R2000.endpoints_ok) (sorted_of_strict _ R2000.strict)

theorem row2001 : RowHistogram (V2K14MovingAffine15.part10[1]) := by
  let r := V2K14MovingAffine15.part10[1]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2001.groups R2001.strict
  · rw [show r.sourceIndex = 2045 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2001.tape R2001.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2001.groups
      R2001.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2001.weights by decide +kernel]
        exact R2001.endpoints_ok) (sorted_of_strict _ R2001.strict)

theorem row2002 : RowHistogram (V2K14MovingAffine15.part10[2]) := by
  let r := V2K14MovingAffine15.part10[2]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2002.groups R2002.strict
  · rw [show r.sourceIndex = 2046 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2002.tape R2002.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2002.groups
      R2002.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2002.weights by decide +kernel]
        exact R2002.endpoints_ok) (sorted_of_strict _ R2002.strict)

theorem row2003 : RowHistogram (V2K14MovingAffine15.part10[3]) := by
  let r := V2K14MovingAffine15.part10[3]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2003.groups R2003.strict
  · rw [show r.sourceIndex = 2047 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2003.tape R2003.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2003.groups
      R2003.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2003.weights by decide +kernel]
        exact R2003.endpoints_ok) (sorted_of_strict _ R2003.strict)

theorem row2004 : RowHistogram (V2K14MovingAffine15.part10[4]) := by
  let r := V2K14MovingAffine15.part10[4]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2004.groups R2004.strict
  · rw [show r.sourceIndex = 2048 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2004.tape R2004.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2004.groups
      R2004.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2004.weights by decide +kernel]
        exact R2004.endpoints_ok) (sorted_of_strict _ R2004.strict)

theorem row2005 : RowHistogram (V2K14MovingAffine15.part10[5]) := by
  let r := V2K14MovingAffine15.part10[5]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2005.groups R2005.strict
  · rw [show r.sourceIndex = 2049 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2005.tape R2005.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2005.groups
      R2005.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2005.weights by decide +kernel]
        exact R2005.endpoints_ok) (sorted_of_strict _ R2005.strict)

theorem row2006 : RowHistogram (V2K14MovingAffine15.part10[6]) := by
  let r := V2K14MovingAffine15.part10[6]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2006.groups R2006.strict
  · rw [show r.sourceIndex = 2050 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2006.tape R2006.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2006.groups
      R2006.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2006.weights by decide +kernel]
        exact R2006.endpoints_ok) (sorted_of_strict _ R2006.strict)

theorem row2007 : RowHistogram (V2K14MovingAffine15.part10[7]) := by
  let r := V2K14MovingAffine15.part10[7]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2007.groups R2007.strict
  · rw [show r.sourceIndex = 2051 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2007.tape R2007.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2007.groups
      R2007.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2007.weights by decide +kernel]
        exact R2007.endpoints_ok) (sorted_of_strict _ R2007.strict)

theorem V2K14GroupRows250_covered : ∀ r ∈ V2K14MovingAffine15.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2000
  · exact row2001
  · exact row2002
  · exact row2003
  · exact row2004
  · exact row2005
  · exact row2006
  · exact row2007

end DistinctCycleLengths.V2K14Moving.GroupChecks
