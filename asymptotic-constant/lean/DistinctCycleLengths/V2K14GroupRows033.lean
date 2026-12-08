module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0264
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0265
public import DistinctCycleLengths.V2K14GroupEvidence0266
public import DistinctCycleLengths.V2K14GroupEvidence0267
public import DistinctCycleLengths.V2K14GroupEvidence0268
public import DistinctCycleLengths.V2K14GroupEvidence0269
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0270
public import DistinctCycleLengths.V2K14GroupEvidence0271

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row264 : RowHistogram (V2K14MovingAffine02.part1[0]) := by
  let r := V2K14MovingAffine02.part1[0]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R264.groups R264.strict
  · rw [show r.sourceIndex = 295 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R264.tape R264.word (explicit_masks _) R264.groups
      R264.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R264.weights by decide +kernel]
        exact R264.endpoints_ok) (sorted_of_strict _ R264.strict)

theorem row265 : RowHistogram (V2K14MovingAffine02.part1[1]) := by
  let r := V2K14MovingAffine02.part1[1]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R265.groups R265.strict
  · rw [show r.sourceIndex = 296 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R265.tape R265.word (explicit_masks _) R265.groups
      R265.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R265.weights by decide +kernel]
        exact R265.endpoints_ok) (sorted_of_strict _ R265.strict)

theorem row266 : RowHistogram (V2K14MovingAffine02.part1[2]) := by
  let r := V2K14MovingAffine02.part1[2]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R266.groups R266.strict
  · rw [show r.sourceIndex = 297 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R266.tape R266.word (explicit_masks _) R266.groups
      R266.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R266.weights by decide +kernel]
        exact R266.endpoints_ok) (sorted_of_strict _ R266.strict)

theorem row267 : RowHistogram (V2K14MovingAffine02.part1[3]) := by
  let r := V2K14MovingAffine02.part1[3]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R267.groups R267.strict
  · rw [show r.sourceIndex = 298 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R267.tape R267.word (explicit_masks _) R267.groups
      R267.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R267.weights by decide +kernel]
        exact R267.endpoints_ok) (sorted_of_strict _ R267.strict)

theorem row268 : RowHistogram (V2K14MovingAffine02.part1[4]) := by
  let r := V2K14MovingAffine02.part1[4]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R268.groups R268.strict
  · rw [show r.sourceIndex = 299 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R268.tape R268.word (explicit_masks _) R268.groups
      R268.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R268.weights by decide +kernel]
        exact R268.endpoints_ok) (sorted_of_strict _ R268.strict)

theorem row269 : RowHistogram (V2K14MovingAffine02.part1[5]) := by
  let r := V2K14MovingAffine02.part1[5]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R269.groups R269.strict
  · rw [show r.sourceIndex = 300 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R269.tape R269.word (explicit_masks _) R269.groups
      R269.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R269.weights by decide +kernel]
        exact R269.endpoints_ok) (sorted_of_strict _ R269.strict)

theorem row270 : RowHistogram (V2K14MovingAffine02.part1[6]) := by
  let r := V2K14MovingAffine02.part1[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R270.groups R270.strict
  · rw [show r.sourceIndex = 301 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R270.tape R270.word (explicit_masks _) R270.groups
      R270.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R270.weights by decide +kernel]
        exact R270.endpoints_ok) (sorted_of_strict _ R270.strict)

theorem row271 : RowHistogram (V2K14MovingAffine02.part1[7]) := by
  let r := V2K14MovingAffine02.part1[7]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R271.groups R271.strict
  · rw [show r.sourceIndex = 302 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R271.tape R271.word (explicit_masks _) R271.groups
      R271.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R271.weights by decide +kernel]
        exact R271.endpoints_ok) (sorted_of_strict _ R271.strict)

theorem V2K14GroupRows033_covered : ∀ r ∈ V2K14MovingAffine02.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row264
  · exact row265
  · exact row266
  · exact row267
  · exact row268
  · exact row269
  · exact row270
  · exact row271

end DistinctCycleLengths.V2K14Moving.GroupChecks
