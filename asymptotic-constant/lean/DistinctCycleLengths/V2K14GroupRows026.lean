module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0208
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0209
public import DistinctCycleLengths.V2K14GroupEvidence0210
public import DistinctCycleLengths.V2K14GroupEvidence0211
public import DistinctCycleLengths.V2K14GroupEvidence0212
public import DistinctCycleLengths.V2K14GroupEvidence0213
public import DistinctCycleLengths.V2K14GroupEvidence0214
public import DistinctCycleLengths.V2K14GroupEvidence0215

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row208 : RowHistogram (V2K14MovingAffine01.part10[0]) := by
  let r := V2K14MovingAffine01.part10[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R208.groups R208.strict
  · rw [show r.sourceIndex = 239 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R208.tape R208.word (explicit_masks _) R208.groups
      R208.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R208.weights by decide +kernel]
        exact R208.endpoints_ok) (sorted_of_strict _ R208.strict)

theorem row209 : RowHistogram (V2K14MovingAffine01.part10[1]) := by
  let r := V2K14MovingAffine01.part10[1]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R209.groups R209.strict
  · rw [show r.sourceIndex = 240 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R209.tape R209.word (explicit_masks _) R209.groups
      R209.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R209.weights by decide +kernel]
        exact R209.endpoints_ok) (sorted_of_strict _ R209.strict)

theorem row210 : RowHistogram (V2K14MovingAffine01.part10[2]) := by
  let r := V2K14MovingAffine01.part10[2]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R210.groups R210.strict
  · rw [show r.sourceIndex = 241 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R210.tape R210.word (explicit_masks _) R210.groups
      R210.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R210.weights by decide +kernel]
        exact R210.endpoints_ok) (sorted_of_strict _ R210.strict)

theorem row211 : RowHistogram (V2K14MovingAffine01.part10[3]) := by
  let r := V2K14MovingAffine01.part10[3]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R211.groups R211.strict
  · rw [show r.sourceIndex = 242 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R211.tape R211.word (explicit_masks _) R211.groups
      R211.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R211.weights by decide +kernel]
        exact R211.endpoints_ok) (sorted_of_strict _ R211.strict)

theorem row212 : RowHistogram (V2K14MovingAffine01.part10[4]) := by
  let r := V2K14MovingAffine01.part10[4]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R212.groups R212.strict
  · rw [show r.sourceIndex = 243 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R212.tape R212.word (explicit_masks _) R212.groups
      R212.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R212.weights by decide +kernel]
        exact R212.endpoints_ok) (sorted_of_strict _ R212.strict)

theorem row213 : RowHistogram (V2K14MovingAffine01.part10[5]) := by
  let r := V2K14MovingAffine01.part10[5]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R213.groups R213.strict
  · rw [show r.sourceIndex = 244 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R213.tape R213.word (explicit_masks _) R213.groups
      R213.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R213.weights by decide +kernel]
        exact R213.endpoints_ok) (sorted_of_strict _ R213.strict)

theorem row214 : RowHistogram (V2K14MovingAffine01.part10[6]) := by
  let r := V2K14MovingAffine01.part10[6]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R214.groups R214.strict
  · rw [show r.sourceIndex = 245 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R214.tape R214.word (explicit_masks _) R214.groups
      R214.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R214.weights by decide +kernel]
        exact R214.endpoints_ok) (sorted_of_strict _ R214.strict)

theorem row215 : RowHistogram (V2K14MovingAffine01.part10[7]) := by
  let r := V2K14MovingAffine01.part10[7]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R215.groups R215.strict
  · rw [show r.sourceIndex = 246 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R215.tape R215.word (explicit_masks _) R215.groups
      R215.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R215.weights by decide +kernel]
        exact R215.endpoints_ok) (sorted_of_strict _ R215.strict)

theorem V2K14GroupRows026_covered : ∀ r ∈ V2K14MovingAffine01.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row208
  · exact row209
  · exact row210
  · exact row211
  · exact row212
  · exact row213
  · exact row214
  · exact row215

end DistinctCycleLengths.V2K14Moving.GroupChecks
