module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0800
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence0801
public import DistinctCycleLengths.V2K14GroupEvidence0802
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0803
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0804
public import DistinctCycleLengths.V2K14GroupEvidence0805
public import DistinctCycleLengths.V2K14GroupEvidence0806
public import DistinctCycleLengths.V2K14GroupEvidence0807

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row800 : RowHistogram (V2K14MovingAffine06.part4[0]) := by
  let r := V2K14MovingAffine06.part4[0]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R800.groups R800.strict
  · rw [show r.sourceIndex = 831 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R800.tape R800.word (explicit_masks _) R800.groups
      R800.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R800.weights by decide +kernel]
        exact R800.endpoints_ok) (sorted_of_strict _ R800.strict)

theorem row801 : RowHistogram (V2K14MovingAffine06.part4[1]) := by
  let r := V2K14MovingAffine06.part4[1]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R801.groups R801.strict
  · rw [show r.sourceIndex = 832 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R801.tape R801.word (explicit_masks _) R801.groups
      R801.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R801.weights by decide +kernel]
        exact R801.endpoints_ok) (sorted_of_strict _ R801.strict)

theorem row802 : RowHistogram (V2K14MovingAffine06.part4[2]) := by
  let r := V2K14MovingAffine06.part4[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R802.groups R802.strict
  · rw [show r.sourceIndex = 833 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R802.tape R802.word (explicit_masks _) R802.groups
      R802.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R802.weights by decide +kernel]
        exact R802.endpoints_ok) (sorted_of_strict _ R802.strict)

theorem row803 : RowHistogram (V2K14MovingAffine06.part4[3]) := by
  let r := V2K14MovingAffine06.part4[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R803.groups R803.strict
  · rw [show r.sourceIndex = 834 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R803.tape R803.word (explicit_masks _) R803.groups
      R803.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R803.weights by decide +kernel]
        exact R803.endpoints_ok) (sorted_of_strict _ R803.strict)

theorem row804 : RowHistogram (V2K14MovingAffine06.part4[4]) := by
  let r := V2K14MovingAffine06.part4[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R804.groups R804.strict
  · rw [show r.sourceIndex = 835 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R804.tape R804.word (explicit_masks _) R804.groups
      R804.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R804.weights by decide +kernel]
        exact R804.endpoints_ok) (sorted_of_strict _ R804.strict)

theorem row805 : RowHistogram (V2K14MovingAffine06.part4[5]) := by
  let r := V2K14MovingAffine06.part4[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R805.groups R805.strict
  · rw [show r.sourceIndex = 836 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R805.tape R805.word (explicit_masks _) R805.groups
      R805.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R805.weights by decide +kernel]
        exact R805.endpoints_ok) (sorted_of_strict _ R805.strict)

theorem row806 : RowHistogram (V2K14MovingAffine06.part4[6]) := by
  let r := V2K14MovingAffine06.part4[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R806.groups R806.strict
  · rw [show r.sourceIndex = 837 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R806.tape R806.word (explicit_masks _) R806.groups
      R806.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R806.weights by decide +kernel]
        exact R806.endpoints_ok) (sorted_of_strict _ R806.strict)

theorem row807 : RowHistogram (V2K14MovingAffine06.part4[7]) := by
  let r := V2K14MovingAffine06.part4[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R807.groups R807.strict
  · rw [show r.sourceIndex = 838 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R807.tape R807.word (explicit_masks _) R807.groups
      R807.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R807.weights by decide +kernel]
        exact R807.endpoints_ok) (sorted_of_strict _ R807.strict)

theorem V2K14GroupRows100_covered : ∀ r ∈ V2K14MovingAffine06.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row800
  · exact row801
  · exact row802
  · exact row803
  · exact row804
  · exact row805
  · exact row806
  · exact row807

end DistinctCycleLengths.V2K14Moving.GroupChecks
