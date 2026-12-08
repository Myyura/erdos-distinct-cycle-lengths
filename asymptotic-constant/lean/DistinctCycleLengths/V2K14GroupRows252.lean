module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2016
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2017
public import DistinctCycleLengths.V2K14GroupEvidence2018
public import DistinctCycleLengths.V2K14LargeTape153
public import DistinctCycleLengths.V2K14GroupEvidence2019
public import DistinctCycleLengths.V2K14GroupEvidence2020
public import DistinctCycleLengths.V2K14GroupEvidence2021
public import DistinctCycleLengths.V2K14LargeTape328
public import DistinctCycleLengths.V2K14GroupEvidence2022
public import DistinctCycleLengths.V2K14GroupEvidence2023

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2016 : RowHistogram (V2K14MovingAffine15.part12[0]) := by
  let r := V2K14MovingAffine15.part12[0]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2016.groups R2016.strict
  · rw [show r.sourceIndex = 2060 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2016.tape R2016.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2016.groups
      R2016.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2016.weights by decide +kernel]
        exact R2016.endpoints_ok) (sorted_of_strict _ R2016.strict)

theorem row2017 : RowHistogram (V2K14MovingAffine15.part12[1]) := by
  let r := V2K14MovingAffine15.part12[1]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2017.groups R2017.strict
  · rw [show r.sourceIndex = 2061 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2017.tape R2017.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2017.groups
      R2017.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2017.weights by decide +kernel]
        exact R2017.endpoints_ok) (sorted_of_strict _ R2017.strict)

theorem row2018 : RowHistogram (V2K14MovingAffine15.part12[2]) := by
  let r := V2K14MovingAffine15.part12[2]
  let s := (LargeSpectra.data153.complete LargeSpectra.valid153 LargeSpectra.unique153)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2018.groups R2018.strict
  · rw [show r.sourceIndex = 2062 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2018.tape R2018.word (canonical_masks LargeSpectra.data153 LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid) R2018.groups
      R2018.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2018.weights by decide +kernel]
        exact R2018.endpoints_ok) (sorted_of_strict _ R2018.strict)

theorem row2019 : RowHistogram (V2K14MovingAffine15.part12[3]) := by
  let r := V2K14MovingAffine15.part12[3]
  let s := (LargeSpectra.data153.complete LargeSpectra.valid153 LargeSpectra.unique153)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2019.groups R2019.strict
  · rw [show r.sourceIndex = 2063 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2019.tape R2019.word (canonical_masks LargeSpectra.data153 LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid) R2019.groups
      R2019.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2019.weights by decide +kernel]
        exact R2019.endpoints_ok) (sorted_of_strict _ R2019.strict)

theorem row2020 : RowHistogram (V2K14MovingAffine15.part12[4]) := by
  let r := V2K14MovingAffine15.part12[4]
  let s := (LargeSpectra.data153.complete LargeSpectra.valid153 LargeSpectra.unique153)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2020.groups R2020.strict
  · rw [show r.sourceIndex = 2064 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2020.tape R2020.word (canonical_masks LargeSpectra.data153 LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid) R2020.groups
      R2020.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2020.weights by decide +kernel]
        exact R2020.endpoints_ok) (sorted_of_strict _ R2020.strict)

theorem row2021 : RowHistogram (V2K14MovingAffine15.part12[5]) := by
  let r := V2K14MovingAffine15.part12[5]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2021.groups R2021.strict
  · rw [show r.sourceIndex = 2065 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2021.tape R2021.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2021.groups
      R2021.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2021.weights by decide +kernel]
        exact R2021.endpoints_ok) (sorted_of_strict _ R2021.strict)

theorem row2022 : RowHistogram (V2K14MovingAffine15.part12[6]) := by
  let r := V2K14MovingAffine15.part12[6]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2022.groups R2022.strict
  · rw [show r.sourceIndex = 2066 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2022.tape R2022.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2022.groups
      R2022.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2022.weights by decide +kernel]
        exact R2022.endpoints_ok) (sorted_of_strict _ R2022.strict)

theorem row2023 : RowHistogram (V2K14MovingAffine15.part12[7]) := by
  let r := V2K14MovingAffine15.part12[7]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2023.groups R2023.strict
  · rw [show r.sourceIndex = 2067 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2023.tape R2023.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2023.groups
      R2023.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2023.weights by decide +kernel]
        exact R2023.endpoints_ok) (sorted_of_strict _ R2023.strict)

theorem V2K14GroupRows252_covered : ∀ r ∈ V2K14MovingAffine15.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2016
  · exact row2017
  · exact row2018
  · exact row2019
  · exact row2020
  · exact row2021
  · exact row2022
  · exact row2023

end DistinctCycleLengths.V2K14Moving.GroupChecks
