module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2816
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence2817
public import DistinctCycleLengths.V2K14LargeTape349
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2817
public import DistinctCycleLengths.V2K14GroupEvidence2818
public import DistinctCycleLengths.V2K14MidShape091
public import DistinctCycleLengths.V2K14GroupEvidence2819
public import DistinctCycleLengths.V2K14LargeTape357
public import DistinctCycleLengths.V2K14GroupReport2819

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2816 : RowHistogram (V2K14MovingAffine22.part0[0]) := by
  let r := V2K14MovingAffine22.part0[0]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2816.groups R2816.strict
  · rw [show r.sourceIndex = 2860 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2816.tape R2816.word (explicit_masks _) R2816.groups
      R2816.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2816.weights by decide +kernel]
        exact R2816.endpoints_ok) (sorted_of_strict _ R2816.strict)

theorem row2817 : RowHistogram (V2K14MovingAffine22.part0[1]) := by
  let r := V2K14MovingAffine22.part0[1]
  let s := (LargeSpectra.data349.fromTape LargeSpectra.valid349 LargeSpectra.unique349 LargeSpectra.Tape349.bits LargeSpectra.Tape349.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data349.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2817.groups R2817.strict
  · rw [show r.sourceIndex = 2861 by decide +kernel]
    exact R2817.catalogue_report
  · exact physical_grouped r s.data.masks 4096 R2817.tape R2817.word (masks_on_tape LargeSpectra.data349 LargeSpectra.valid349 LargeSpectra.unique349 LargeSpectra.Tape349.bits LargeSpectra.Tape349.valid) R2817.groups
      R2817.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2817.weights by decide +kernel]
        exact R2817.endpoints_ok) (sorted_of_strict _ R2817.strict)

theorem row2818 : RowHistogram (V2K14MovingAffine22.part0[2]) := by
  let r := V2K14MovingAffine22.part0[2]
  let s := MidSpectra.shape91
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2818.groups R2818.strict
  · rw [show r.sourceIndex = 2862 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 178 R2818.tape R2818.word (explicit_masks _) R2818.groups
      R2818.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2818.weights by decide +kernel]
        exact R2818.endpoints_ok) (sorted_of_strict _ R2818.strict)

theorem row2819 : RowHistogram (V2K14MovingAffine22.part0[3]) := by
  let r := V2K14MovingAffine22.part0[3]
  let s := (LargeSpectra.data357.fromTape LargeSpectra.valid357 LargeSpectra.unique357 LargeSpectra.Tape357.bits LargeSpectra.Tape357.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data357.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2819.groups R2819.strict
  · rw [show r.sourceIndex = 2863 by decide +kernel]
    exact R2819.catalogue_report
  · exact physical_grouped r s.data.masks 8192 R2819.tape R2819.word (masks_on_tape LargeSpectra.data357 LargeSpectra.valid357 LargeSpectra.unique357 LargeSpectra.Tape357.bits LargeSpectra.Tape357.valid) R2819.groups
      R2819.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2819.weights by decide +kernel]
        exact R2819.endpoints_ok) (sorted_of_strict _ R2819.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
