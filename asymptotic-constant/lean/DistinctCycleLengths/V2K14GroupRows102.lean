module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0816
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0817
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0818
public import DistinctCycleLengths.V2K14GroupEvidence0819
public import DistinctCycleLengths.V2K14GroupEvidence0820
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0821
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0822
public import DistinctCycleLengths.V2K14GroupEvidence0823

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row816 : RowHistogram (V2K14MovingAffine06.part6[0]) := by
  let r := V2K14MovingAffine06.part6[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R816.groups R816.strict
  · rw [show r.sourceIndex = 847 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R816.tape R816.word (explicit_masks _) R816.groups
      R816.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R816.weights by decide +kernel]
        exact R816.endpoints_ok) (sorted_of_strict _ R816.strict)

theorem row817 : RowHistogram (V2K14MovingAffine06.part6[1]) := by
  let r := V2K14MovingAffine06.part6[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R817.groups R817.strict
  · rw [show r.sourceIndex = 848 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R817.tape R817.word (explicit_masks _) R817.groups
      R817.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R817.weights by decide +kernel]
        exact R817.endpoints_ok) (sorted_of_strict _ R817.strict)

theorem row818 : RowHistogram (V2K14MovingAffine06.part6[2]) := by
  let r := V2K14MovingAffine06.part6[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R818.groups R818.strict
  · rw [show r.sourceIndex = 849 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R818.tape R818.word (explicit_masks _) R818.groups
      R818.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R818.weights by decide +kernel]
        exact R818.endpoints_ok) (sorted_of_strict _ R818.strict)

theorem row819 : RowHistogram (V2K14MovingAffine06.part6[3]) := by
  let r := V2K14MovingAffine06.part6[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R819.groups R819.strict
  · rw [show r.sourceIndex = 850 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R819.tape R819.word (explicit_masks _) R819.groups
      R819.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R819.weights by decide +kernel]
        exact R819.endpoints_ok) (sorted_of_strict _ R819.strict)

theorem row820 : RowHistogram (V2K14MovingAffine06.part6[4]) := by
  let r := V2K14MovingAffine06.part6[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R820.groups R820.strict
  · rw [show r.sourceIndex = 851 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R820.tape R820.word (explicit_masks _) R820.groups
      R820.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R820.weights by decide +kernel]
        exact R820.endpoints_ok) (sorted_of_strict _ R820.strict)

theorem row821 : RowHistogram (V2K14MovingAffine06.part6[5]) := by
  let r := V2K14MovingAffine06.part6[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R821.groups R821.strict
  · rw [show r.sourceIndex = 852 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R821.tape R821.word (explicit_masks _) R821.groups
      R821.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R821.weights by decide +kernel]
        exact R821.endpoints_ok) (sorted_of_strict _ R821.strict)

theorem row822 : RowHistogram (V2K14MovingAffine06.part6[6]) := by
  let r := V2K14MovingAffine06.part6[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R822.groups R822.strict
  · rw [show r.sourceIndex = 853 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R822.tape R822.word (explicit_masks _) R822.groups
      R822.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R822.weights by decide +kernel]
        exact R822.endpoints_ok) (sorted_of_strict _ R822.strict)

theorem row823 : RowHistogram (V2K14MovingAffine06.part6[7]) := by
  let r := V2K14MovingAffine06.part6[7]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R823.groups R823.strict
  · rw [show r.sourceIndex = 854 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R823.tape R823.word (explicit_masks _) R823.groups
      R823.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R823.weights by decide +kernel]
        exact R823.endpoints_ok) (sorted_of_strict _ R823.strict)

theorem V2K14GroupRows102_covered : ∀ r ∈ V2K14MovingAffine06.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row816
  · exact row817
  · exact row818
  · exact row819
  · exact row820
  · exact row821
  · exact row822
  · exact row823

end DistinctCycleLengths.V2K14Moving.GroupChecks
