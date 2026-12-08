module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2008
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2009
public import DistinctCycleLengths.V2K14GroupEvidence2010
public import DistinctCycleLengths.V2K14GroupEvidence2011
public import DistinctCycleLengths.V2K14GroupEvidence2012
public import DistinctCycleLengths.V2K14GroupEvidence2013
public import DistinctCycleLengths.V2K14GroupEvidence2014
public import DistinctCycleLengths.V2K14GroupEvidence2015

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2008 : RowHistogram (V2K14MovingAffine15.part11[0]) := by
  let r := V2K14MovingAffine15.part11[0]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2008.groups R2008.strict
  · rw [show r.sourceIndex = 2052 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2008.tape R2008.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2008.groups
      R2008.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2008.weights by decide +kernel]
        exact R2008.endpoints_ok) (sorted_of_strict _ R2008.strict)

theorem row2009 : RowHistogram (V2K14MovingAffine15.part11[1]) := by
  let r := V2K14MovingAffine15.part11[1]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2009.groups R2009.strict
  · rw [show r.sourceIndex = 2053 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2009.tape R2009.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2009.groups
      R2009.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2009.weights by decide +kernel]
        exact R2009.endpoints_ok) (sorted_of_strict _ R2009.strict)

theorem row2010 : RowHistogram (V2K14MovingAffine15.part11[2]) := by
  let r := V2K14MovingAffine15.part11[2]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2010.groups R2010.strict
  · rw [show r.sourceIndex = 2054 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2010.tape R2010.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2010.groups
      R2010.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2010.weights by decide +kernel]
        exact R2010.endpoints_ok) (sorted_of_strict _ R2010.strict)

theorem row2011 : RowHistogram (V2K14MovingAffine15.part11[3]) := by
  let r := V2K14MovingAffine15.part11[3]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2011.groups R2011.strict
  · rw [show r.sourceIndex = 2055 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2011.tape R2011.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2011.groups
      R2011.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2011.weights by decide +kernel]
        exact R2011.endpoints_ok) (sorted_of_strict _ R2011.strict)

theorem row2012 : RowHistogram (V2K14MovingAffine15.part11[4]) := by
  let r := V2K14MovingAffine15.part11[4]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2012.groups R2012.strict
  · rw [show r.sourceIndex = 2056 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2012.tape R2012.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2012.groups
      R2012.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2012.weights by decide +kernel]
        exact R2012.endpoints_ok) (sorted_of_strict _ R2012.strict)

theorem row2013 : RowHistogram (V2K14MovingAffine15.part11[5]) := by
  let r := V2K14MovingAffine15.part11[5]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2013.groups R2013.strict
  · rw [show r.sourceIndex = 2057 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2013.tape R2013.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2013.groups
      R2013.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2013.weights by decide +kernel]
        exact R2013.endpoints_ok) (sorted_of_strict _ R2013.strict)

theorem row2014 : RowHistogram (V2K14MovingAffine15.part11[6]) := by
  let r := V2K14MovingAffine15.part11[6]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2014.groups R2014.strict
  · rw [show r.sourceIndex = 2058 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2014.tape R2014.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2014.groups
      R2014.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2014.weights by decide +kernel]
        exact R2014.endpoints_ok) (sorted_of_strict _ R2014.strict)

theorem row2015 : RowHistogram (V2K14MovingAffine15.part11[7]) := by
  let r := V2K14MovingAffine15.part11[7]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2015.groups R2015.strict
  · rw [show r.sourceIndex = 2059 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2015.tape R2015.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2015.groups
      R2015.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2015.weights by decide +kernel]
        exact R2015.endpoints_ok) (sorted_of_strict _ R2015.strict)

theorem V2K14GroupRows251_covered : ∀ r ∈ V2K14MovingAffine15.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2008
  · exact row2009
  · exact row2010
  · exact row2011
  · exact row2012
  · exact row2013
  · exact row2014
  · exact row2015

end DistinctCycleLengths.V2K14Moving.GroupChecks
