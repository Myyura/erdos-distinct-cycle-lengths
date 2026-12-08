module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0784
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0785
public import DistinctCycleLengths.V2K14GroupEvidence0786
public import DistinctCycleLengths.V2K14GroupEvidence0787
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0788
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0789
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0790
public import DistinctCycleLengths.V2K14GroupEvidence0791

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row784 : RowHistogram (V2K14MovingAffine06.part2[0]) := by
  let r := V2K14MovingAffine06.part2[0]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R784.groups R784.strict
  · rw [show r.sourceIndex = 815 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R784.tape R784.word (explicit_masks _) R784.groups
      R784.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R784.weights by decide +kernel]
        exact R784.endpoints_ok) (sorted_of_strict _ R784.strict)

theorem row785 : RowHistogram (V2K14MovingAffine06.part2[1]) := by
  let r := V2K14MovingAffine06.part2[1]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R785.groups R785.strict
  · rw [show r.sourceIndex = 816 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R785.tape R785.word (explicit_masks _) R785.groups
      R785.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R785.weights by decide +kernel]
        exact R785.endpoints_ok) (sorted_of_strict _ R785.strict)

theorem row786 : RowHistogram (V2K14MovingAffine06.part2[2]) := by
  let r := V2K14MovingAffine06.part2[2]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R786.groups R786.strict
  · rw [show r.sourceIndex = 817 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R786.tape R786.word (explicit_masks _) R786.groups
      R786.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R786.weights by decide +kernel]
        exact R786.endpoints_ok) (sorted_of_strict _ R786.strict)

theorem row787 : RowHistogram (V2K14MovingAffine06.part2[3]) := by
  let r := V2K14MovingAffine06.part2[3]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R787.groups R787.strict
  · rw [show r.sourceIndex = 818 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R787.tape R787.word (explicit_masks _) R787.groups
      R787.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R787.weights by decide +kernel]
        exact R787.endpoints_ok) (sorted_of_strict _ R787.strict)

theorem row788 : RowHistogram (V2K14MovingAffine06.part2[4]) := by
  let r := V2K14MovingAffine06.part2[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R788.groups R788.strict
  · rw [show r.sourceIndex = 819 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R788.tape R788.word (explicit_masks _) R788.groups
      R788.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R788.weights by decide +kernel]
        exact R788.endpoints_ok) (sorted_of_strict _ R788.strict)

theorem row789 : RowHistogram (V2K14MovingAffine06.part2[5]) := by
  let r := V2K14MovingAffine06.part2[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R789.groups R789.strict
  · rw [show r.sourceIndex = 820 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R789.tape R789.word (explicit_masks _) R789.groups
      R789.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R789.weights by decide +kernel]
        exact R789.endpoints_ok) (sorted_of_strict _ R789.strict)

theorem row790 : RowHistogram (V2K14MovingAffine06.part2[6]) := by
  let r := V2K14MovingAffine06.part2[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R790.groups R790.strict
  · rw [show r.sourceIndex = 821 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R790.tape R790.word (explicit_masks _) R790.groups
      R790.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R790.weights by decide +kernel]
        exact R790.endpoints_ok) (sorted_of_strict _ R790.strict)

theorem row791 : RowHistogram (V2K14MovingAffine06.part2[7]) := by
  let r := V2K14MovingAffine06.part2[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R791.groups R791.strict
  · rw [show r.sourceIndex = 822 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R791.tape R791.word (explicit_masks _) R791.groups
      R791.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R791.weights by decide +kernel]
        exact R791.endpoints_ok) (sorted_of_strict _ R791.strict)

theorem V2K14GroupRows098_covered : ∀ r ∈ V2K14MovingAffine06.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row784
  · exact row785
  · exact row786
  · exact row787
  · exact row788
  · exact row789
  · exact row790
  · exact row791

end DistinctCycleLengths.V2K14Moving.GroupChecks
