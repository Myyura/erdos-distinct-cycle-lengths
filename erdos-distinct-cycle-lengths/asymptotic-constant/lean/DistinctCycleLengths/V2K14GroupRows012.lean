module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0096
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0097
public import DistinctCycleLengths.V2K14GroupEvidence0098
public import DistinctCycleLengths.V2K14Shape40
public import DistinctCycleLengths.V2K14GroupEvidence0099
public import DistinctCycleLengths.V2K14GroupEvidence0100
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0101
public import DistinctCycleLengths.V2K14GroupEvidence0102
public import DistinctCycleLengths.V2K14GroupEvidence0103

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row96 : RowHistogram (V2K14MovingAffine00.part12[0]) := by
  let r := V2K14MovingAffine00.part12[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R96.groups R96.strict
  · rw [show r.sourceIndex = 127 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R96.tape R96.word (explicit_masks _) R96.groups
      R96.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R96.weights by decide +kernel]
        exact R96.endpoints_ok) (sorted_of_strict _ R96.strict)

theorem row97 : RowHistogram (V2K14MovingAffine00.part12[1]) := by
  let r := V2K14MovingAffine00.part12[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R97.groups R97.strict
  · rw [show r.sourceIndex = 128 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R97.tape R97.word (explicit_masks _) R97.groups
      R97.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R97.weights by decide +kernel]
        exact R97.endpoints_ok) (sorted_of_strict _ R97.strict)

theorem row98 : RowHistogram (V2K14MovingAffine00.part12[2]) := by
  let r := V2K14MovingAffine00.part12[2]
  let s := Spectra.shape160
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R98.groups R98.strict
  · rw [show r.sourceIndex = 129 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R98.tape R98.word (explicit_masks _) R98.groups
      R98.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R98.weights by decide +kernel]
        exact R98.endpoints_ok) (sorted_of_strict _ R98.strict)

theorem row99 : RowHistogram (V2K14MovingAffine00.part12[3]) := by
  let r := V2K14MovingAffine00.part12[3]
  let s := Spectra.shape160
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R99.groups R99.strict
  · rw [show r.sourceIndex = 130 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R99.tape R99.word (explicit_masks _) R99.groups
      R99.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R99.weights by decide +kernel]
        exact R99.endpoints_ok) (sorted_of_strict _ R99.strict)

theorem row100 : RowHistogram (V2K14MovingAffine00.part12[4]) := by
  let r := V2K14MovingAffine00.part12[4]
  let s := Spectra.shape118
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R100.groups R100.strict
  · rw [show r.sourceIndex = 131 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R100.tape R100.word (explicit_masks _) R100.groups
      R100.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R100.weights by decide +kernel]
        exact R100.endpoints_ok) (sorted_of_strict _ R100.strict)

theorem row101 : RowHistogram (V2K14MovingAffine00.part12[5]) := by
  let r := V2K14MovingAffine00.part12[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R101.groups R101.strict
  · rw [show r.sourceIndex = 132 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R101.tape R101.word (explicit_masks _) R101.groups
      R101.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R101.weights by decide +kernel]
        exact R101.endpoints_ok) (sorted_of_strict _ R101.strict)

theorem row102 : RowHistogram (V2K14MovingAffine00.part12[6]) := by
  let r := V2K14MovingAffine00.part12[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R102.groups R102.strict
  · rw [show r.sourceIndex = 133 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R102.tape R102.word (explicit_masks _) R102.groups
      R102.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R102.weights by decide +kernel]
        exact R102.endpoints_ok) (sorted_of_strict _ R102.strict)

theorem row103 : RowHistogram (V2K14MovingAffine00.part12[7]) := by
  let r := V2K14MovingAffine00.part12[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R103.groups R103.strict
  · rw [show r.sourceIndex = 134 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R103.tape R103.word (explicit_masks _) R103.groups
      R103.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R103.weights by decide +kernel]
        exact R103.endpoints_ok) (sorted_of_strict _ R103.strict)

theorem V2K14GroupRows012_covered : ∀ r ∈ V2K14MovingAffine00.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103

end DistinctCycleLengths.V2K14Moving.GroupChecks
