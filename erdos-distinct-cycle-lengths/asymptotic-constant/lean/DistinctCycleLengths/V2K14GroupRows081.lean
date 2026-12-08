module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0648
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0649
public import DistinctCycleLengths.V2K14GroupEvidence0650
public import DistinctCycleLengths.V2K14GroupEvidence0651
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0652
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0653
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0654
public import DistinctCycleLengths.V2K14GroupEvidence0655

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row648 : RowHistogram (V2K14MovingAffine05.part1[0]) := by
  let r := V2K14MovingAffine05.part1[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R648.groups R648.strict
  · rw [show r.sourceIndex = 679 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R648.tape R648.word (explicit_masks _) R648.groups
      R648.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R648.weights by decide +kernel]
        exact R648.endpoints_ok) (sorted_of_strict _ R648.strict)

theorem row649 : RowHistogram (V2K14MovingAffine05.part1[1]) := by
  let r := V2K14MovingAffine05.part1[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R649.groups R649.strict
  · rw [show r.sourceIndex = 680 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R649.tape R649.word (explicit_masks _) R649.groups
      R649.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R649.weights by decide +kernel]
        exact R649.endpoints_ok) (sorted_of_strict _ R649.strict)

theorem row650 : RowHistogram (V2K14MovingAffine05.part1[2]) := by
  let r := V2K14MovingAffine05.part1[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R650.groups R650.strict
  · rw [show r.sourceIndex = 681 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R650.tape R650.word (explicit_masks _) R650.groups
      R650.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R650.weights by decide +kernel]
        exact R650.endpoints_ok) (sorted_of_strict _ R650.strict)

theorem row651 : RowHistogram (V2K14MovingAffine05.part1[3]) := by
  let r := V2K14MovingAffine05.part1[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R651.groups R651.strict
  · rw [show r.sourceIndex = 682 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R651.tape R651.word (explicit_masks _) R651.groups
      R651.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R651.weights by decide +kernel]
        exact R651.endpoints_ok) (sorted_of_strict _ R651.strict)

theorem row652 : RowHistogram (V2K14MovingAffine05.part1[4]) := by
  let r := V2K14MovingAffine05.part1[4]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R652.groups R652.strict
  · rw [show r.sourceIndex = 683 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R652.tape R652.word (explicit_masks _) R652.groups
      R652.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R652.weights by decide +kernel]
        exact R652.endpoints_ok) (sorted_of_strict _ R652.strict)

theorem row653 : RowHistogram (V2K14MovingAffine05.part1[5]) := by
  let r := V2K14MovingAffine05.part1[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R653.groups R653.strict
  · rw [show r.sourceIndex = 684 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R653.tape R653.word (explicit_masks _) R653.groups
      R653.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R653.weights by decide +kernel]
        exact R653.endpoints_ok) (sorted_of_strict _ R653.strict)

theorem row654 : RowHistogram (V2K14MovingAffine05.part1[6]) := by
  let r := V2K14MovingAffine05.part1[6]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R654.groups R654.strict
  · rw [show r.sourceIndex = 685 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R654.tape R654.word (explicit_masks _) R654.groups
      R654.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R654.weights by decide +kernel]
        exact R654.endpoints_ok) (sorted_of_strict _ R654.strict)

theorem row655 : RowHistogram (V2K14MovingAffine05.part1[7]) := by
  let r := V2K14MovingAffine05.part1[7]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R655.groups R655.strict
  · rw [show r.sourceIndex = 686 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R655.tape R655.word (explicit_masks _) R655.groups
      R655.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R655.weights by decide +kernel]
        exact R655.endpoints_ok) (sorted_of_strict _ R655.strict)

theorem V2K14GroupRows081_covered : ∀ r ∈ V2K14MovingAffine05.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row648
  · exact row649
  · exact row650
  · exact row651
  · exact row652
  · exact row653
  · exact row654
  · exact row655

end DistinctCycleLengths.V2K14Moving.GroupChecks
