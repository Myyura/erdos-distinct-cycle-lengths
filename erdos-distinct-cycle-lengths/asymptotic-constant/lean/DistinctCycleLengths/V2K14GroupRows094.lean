module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0752
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0753
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0754
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence0755
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0756
public import DistinctCycleLengths.V2K14GroupEvidence0757
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0758
public import DistinctCycleLengths.V2K14GroupEvidence0759

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row752 : RowHistogram (V2K14MovingAffine05.part14[0]) := by
  let r := V2K14MovingAffine05.part14[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R752.groups R752.strict
  · rw [show r.sourceIndex = 783 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R752.tape R752.word (explicit_masks _) R752.groups
      R752.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R752.weights by decide +kernel]
        exact R752.endpoints_ok) (sorted_of_strict _ R752.strict)

theorem row753 : RowHistogram (V2K14MovingAffine05.part14[1]) := by
  let r := V2K14MovingAffine05.part14[1]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R753.groups R753.strict
  · rw [show r.sourceIndex = 784 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R753.tape R753.word (explicit_masks _) R753.groups
      R753.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R753.weights by decide +kernel]
        exact R753.endpoints_ok) (sorted_of_strict _ R753.strict)

theorem row754 : RowHistogram (V2K14MovingAffine05.part14[2]) := by
  let r := V2K14MovingAffine05.part14[2]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R754.groups R754.strict
  · rw [show r.sourceIndex = 785 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R754.tape R754.word (explicit_masks _) R754.groups
      R754.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R754.weights by decide +kernel]
        exact R754.endpoints_ok) (sorted_of_strict _ R754.strict)

theorem row755 : RowHistogram (V2K14MovingAffine05.part14[3]) := by
  let r := V2K14MovingAffine05.part14[3]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R755.groups R755.strict
  · rw [show r.sourceIndex = 786 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R755.tape R755.word (explicit_masks _) R755.groups
      R755.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R755.weights by decide +kernel]
        exact R755.endpoints_ok) (sorted_of_strict _ R755.strict)

theorem row756 : RowHistogram (V2K14MovingAffine05.part14[4]) := by
  let r := V2K14MovingAffine05.part14[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R756.groups R756.strict
  · rw [show r.sourceIndex = 787 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R756.tape R756.word (explicit_masks _) R756.groups
      R756.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R756.weights by decide +kernel]
        exact R756.endpoints_ok) (sorted_of_strict _ R756.strict)

theorem row757 : RowHistogram (V2K14MovingAffine05.part14[5]) := by
  let r := V2K14MovingAffine05.part14[5]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R757.groups R757.strict
  · rw [show r.sourceIndex = 788 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R757.tape R757.word (explicit_masks _) R757.groups
      R757.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R757.weights by decide +kernel]
        exact R757.endpoints_ok) (sorted_of_strict _ R757.strict)

theorem row758 : RowHistogram (V2K14MovingAffine05.part14[6]) := by
  let r := V2K14MovingAffine05.part14[6]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R758.groups R758.strict
  · rw [show r.sourceIndex = 789 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R758.tape R758.word (explicit_masks _) R758.groups
      R758.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R758.weights by decide +kernel]
        exact R758.endpoints_ok) (sorted_of_strict _ R758.strict)

theorem row759 : RowHistogram (V2K14MovingAffine05.part14[7]) := by
  let r := V2K14MovingAffine05.part14[7]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R759.groups R759.strict
  · rw [show r.sourceIndex = 790 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R759.tape R759.word (explicit_masks _) R759.groups
      R759.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R759.weights by decide +kernel]
        exact R759.endpoints_ok) (sorted_of_strict _ R759.strict)

theorem V2K14GroupRows094_covered : ∀ r ∈ V2K14MovingAffine05.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row752
  · exact row753
  · exact row754
  · exact row755
  · exact row756
  · exact row757
  · exact row758
  · exact row759

end DistinctCycleLengths.V2K14Moving.GroupChecks
