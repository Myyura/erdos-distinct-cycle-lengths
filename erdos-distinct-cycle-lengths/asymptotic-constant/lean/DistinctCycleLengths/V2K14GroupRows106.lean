module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0848
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0849
public import DistinctCycleLengths.V2K14GroupEvidence0850
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0851
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0852
public import DistinctCycleLengths.V2K14GroupEvidence0853
public import DistinctCycleLengths.V2K14GroupEvidence0854
public import DistinctCycleLengths.V2K14GroupEvidence0855
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row848 : RowHistogram (V2K14MovingAffine06.part10[0]) := by
  let r := V2K14MovingAffine06.part10[0]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R848.groups R848.strict
  · rw [show r.sourceIndex = 879 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R848.tape R848.word (explicit_masks _) R848.groups
      R848.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R848.weights by decide +kernel]
        exact R848.endpoints_ok) (sorted_of_strict _ R848.strict)

theorem row849 : RowHistogram (V2K14MovingAffine06.part10[1]) := by
  let r := V2K14MovingAffine06.part10[1]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R849.groups R849.strict
  · rw [show r.sourceIndex = 880 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R849.tape R849.word (explicit_masks _) R849.groups
      R849.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R849.weights by decide +kernel]
        exact R849.endpoints_ok) (sorted_of_strict _ R849.strict)

theorem row850 : RowHistogram (V2K14MovingAffine06.part10[2]) := by
  let r := V2K14MovingAffine06.part10[2]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R850.groups R850.strict
  · rw [show r.sourceIndex = 881 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R850.tape R850.word (explicit_masks _) R850.groups
      R850.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R850.weights by decide +kernel]
        exact R850.endpoints_ok) (sorted_of_strict _ R850.strict)

theorem row851 : RowHistogram (V2K14MovingAffine06.part10[3]) := by
  let r := V2K14MovingAffine06.part10[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R851.groups R851.strict
  · rw [show r.sourceIndex = 882 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R851.tape R851.word (explicit_masks _) R851.groups
      R851.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R851.weights by decide +kernel]
        exact R851.endpoints_ok) (sorted_of_strict _ R851.strict)

theorem row852 : RowHistogram (V2K14MovingAffine06.part10[4]) := by
  let r := V2K14MovingAffine06.part10[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R852.groups R852.strict
  · rw [show r.sourceIndex = 883 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R852.tape R852.word (explicit_masks _) R852.groups
      R852.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R852.weights by decide +kernel]
        exact R852.endpoints_ok) (sorted_of_strict _ R852.strict)

theorem row853 : RowHistogram (V2K14MovingAffine06.part10[5]) := by
  let r := V2K14MovingAffine06.part10[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R853.groups R853.strict
  · rw [show r.sourceIndex = 884 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R853.tape R853.word (explicit_masks _) R853.groups
      R853.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R853.weights by decide +kernel]
        exact R853.endpoints_ok) (sorted_of_strict _ R853.strict)

theorem row854 : RowHistogram (V2K14MovingAffine06.part10[6]) := by
  let r := V2K14MovingAffine06.part10[6]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R854.groups R854.strict
  · rw [show r.sourceIndex = 885 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R854.tape R854.word (explicit_masks _) R854.groups
      R854.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R854.weights by decide +kernel]
        exact R854.endpoints_ok) (sorted_of_strict _ R854.strict)

theorem row855 : RowHistogram (V2K14MovingAffine06.part10[7]) := by
  let r := V2K14MovingAffine06.part10[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R855.groups R855.strict
  · rw [show r.sourceIndex = 886 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R855.tape R855.word (explicit_masks _) R855.groups
      R855.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R855.weights by decide +kernel]
        exact R855.endpoints_ok) (sorted_of_strict _ R855.strict)

theorem V2K14GroupRows106_covered : ∀ r ∈ V2K14MovingAffine06.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row848
  · exact row849
  · exact row850
  · exact row851
  · exact row852
  · exact row853
  · exact row854
  · exact row855

end DistinctCycleLengths.V2K14Moving.GroupChecks
