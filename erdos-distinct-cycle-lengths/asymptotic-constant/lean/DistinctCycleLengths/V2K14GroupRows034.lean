module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0272
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0273
public import DistinctCycleLengths.V2K14GroupEvidence0274
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0275
public import DistinctCycleLengths.V2K14GroupEvidence0276
public import DistinctCycleLengths.V2K14GroupEvidence0277
public import DistinctCycleLengths.V2K14GroupEvidence0278
public import DistinctCycleLengths.V2K14GroupEvidence0279

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row272 : RowHistogram (V2K14MovingAffine02.part2[0]) := by
  let r := V2K14MovingAffine02.part2[0]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R272.groups R272.strict
  · rw [show r.sourceIndex = 303 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R272.tape R272.word (explicit_masks _) R272.groups
      R272.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R272.weights by decide +kernel]
        exact R272.endpoints_ok) (sorted_of_strict _ R272.strict)

theorem row273 : RowHistogram (V2K14MovingAffine02.part2[1]) := by
  let r := V2K14MovingAffine02.part2[1]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R273.groups R273.strict
  · rw [show r.sourceIndex = 304 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R273.tape R273.word (explicit_masks _) R273.groups
      R273.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R273.weights by decide +kernel]
        exact R273.endpoints_ok) (sorted_of_strict _ R273.strict)

theorem row274 : RowHistogram (V2K14MovingAffine02.part2[2]) := by
  let r := V2K14MovingAffine02.part2[2]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R274.groups R274.strict
  · rw [show r.sourceIndex = 305 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R274.tape R274.word (explicit_masks _) R274.groups
      R274.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R274.weights by decide +kernel]
        exact R274.endpoints_ok) (sorted_of_strict _ R274.strict)

theorem row275 : RowHistogram (V2K14MovingAffine02.part2[3]) := by
  let r := V2K14MovingAffine02.part2[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R275.groups R275.strict
  · rw [show r.sourceIndex = 306 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R275.tape R275.word (explicit_masks _) R275.groups
      R275.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R275.weights by decide +kernel]
        exact R275.endpoints_ok) (sorted_of_strict _ R275.strict)

theorem row276 : RowHistogram (V2K14MovingAffine02.part2[4]) := by
  let r := V2K14MovingAffine02.part2[4]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R276.groups R276.strict
  · rw [show r.sourceIndex = 307 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R276.tape R276.word (explicit_masks _) R276.groups
      R276.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R276.weights by decide +kernel]
        exact R276.endpoints_ok) (sorted_of_strict _ R276.strict)

theorem row277 : RowHistogram (V2K14MovingAffine02.part2[5]) := by
  let r := V2K14MovingAffine02.part2[5]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R277.groups R277.strict
  · rw [show r.sourceIndex = 308 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R277.tape R277.word (explicit_masks _) R277.groups
      R277.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R277.weights by decide +kernel]
        exact R277.endpoints_ok) (sorted_of_strict _ R277.strict)

theorem row278 : RowHistogram (V2K14MovingAffine02.part2[6]) := by
  let r := V2K14MovingAffine02.part2[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R278.groups R278.strict
  · rw [show r.sourceIndex = 309 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R278.tape R278.word (explicit_masks _) R278.groups
      R278.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R278.weights by decide +kernel]
        exact R278.endpoints_ok) (sorted_of_strict _ R278.strict)

theorem row279 : RowHistogram (V2K14MovingAffine02.part2[7]) := by
  let r := V2K14MovingAffine02.part2[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R279.groups R279.strict
  · rw [show r.sourceIndex = 310 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R279.tape R279.word (explicit_masks _) R279.groups
      R279.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R279.weights by decide +kernel]
        exact R279.endpoints_ok) (sorted_of_strict _ R279.strict)

theorem V2K14GroupRows034_covered : ∀ r ∈ V2K14MovingAffine02.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row272
  · exact row273
  · exact row274
  · exact row275
  · exact row276
  · exact row277
  · exact row278
  · exact row279

end DistinctCycleLengths.V2K14Moving.GroupChecks
