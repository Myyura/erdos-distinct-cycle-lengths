module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2120
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence2121
public import DistinctCycleLengths.V2K14LargeTape286
public import DistinctCycleLengths.V2K14GroupEvidence2122
public import DistinctCycleLengths.V2K14GroupEvidence2123
public import DistinctCycleLengths.V2K14GroupEvidence2124
public import DistinctCycleLengths.V2K14LargeTape260
public import DistinctCycleLengths.V2K14GroupEvidence2125
public import DistinctCycleLengths.V2K14LargeTape274
public import DistinctCycleLengths.V2K14GroupEvidence2126
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence2127

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2120 : RowHistogram (V2K14MovingAffine16.part9[0]) := by
  let r := V2K14MovingAffine16.part9[0]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2120.groups R2120.strict
  · rw [show r.sourceIndex = 2164 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2120.tape R2120.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2120.groups
      R2120.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2120.weights by decide +kernel]
        exact R2120.endpoints_ok) (sorted_of_strict _ R2120.strict)

theorem row2121 : RowHistogram (V2K14MovingAffine16.part9[1]) := by
  let r := V2K14MovingAffine16.part9[1]
  let s := (LargeSpectra.data286.complete LargeSpectra.valid286 LargeSpectra.unique286)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2121.groups R2121.strict
  · rw [show r.sourceIndex = 2165 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2121.tape R2121.word (canonical_masks LargeSpectra.data286 LargeSpectra.valid286 LargeSpectra.unique286 LargeSpectra.Tape286.bits LargeSpectra.Tape286.valid) R2121.groups
      R2121.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2121.weights by decide +kernel]
        exact R2121.endpoints_ok) (sorted_of_strict _ R2121.strict)

theorem row2122 : RowHistogram (V2K14MovingAffine16.part9[2]) := by
  let r := V2K14MovingAffine16.part9[2]
  let s := (LargeSpectra.data286.complete LargeSpectra.valid286 LargeSpectra.unique286)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2122.groups R2122.strict
  · rw [show r.sourceIndex = 2166 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2122.tape R2122.word (canonical_masks LargeSpectra.data286 LargeSpectra.valid286 LargeSpectra.unique286 LargeSpectra.Tape286.bits LargeSpectra.Tape286.valid) R2122.groups
      R2122.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2122.weights by decide +kernel]
        exact R2122.endpoints_ok) (sorted_of_strict _ R2122.strict)

theorem row2123 : RowHistogram (V2K14MovingAffine16.part9[3]) := by
  let r := V2K14MovingAffine16.part9[3]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2123.groups R2123.strict
  · rw [show r.sourceIndex = 2167 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2123.tape R2123.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2123.groups
      R2123.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2123.weights by decide +kernel]
        exact R2123.endpoints_ok) (sorted_of_strict _ R2123.strict)

theorem row2124 : RowHistogram (V2K14MovingAffine16.part9[4]) := by
  let r := V2K14MovingAffine16.part9[4]
  let s := (LargeSpectra.data260.complete LargeSpectra.valid260 LargeSpectra.unique260)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2124.groups R2124.strict
  · rw [show r.sourceIndex = 2168 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2124.tape R2124.word (canonical_masks LargeSpectra.data260 LargeSpectra.valid260 LargeSpectra.unique260 LargeSpectra.Tape260.bits LargeSpectra.Tape260.valid) R2124.groups
      R2124.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2124.weights by decide +kernel]
        exact R2124.endpoints_ok) (sorted_of_strict _ R2124.strict)

theorem row2125 : RowHistogram (V2K14MovingAffine16.part9[5]) := by
  let r := V2K14MovingAffine16.part9[5]
  let s := (LargeSpectra.data274.complete LargeSpectra.valid274 LargeSpectra.unique274)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2125.groups R2125.strict
  · rw [show r.sourceIndex = 2169 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2125.tape R2125.word (canonical_masks LargeSpectra.data274 LargeSpectra.valid274 LargeSpectra.unique274 LargeSpectra.Tape274.bits LargeSpectra.Tape274.valid) R2125.groups
      R2125.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2125.weights by decide +kernel]
        exact R2125.endpoints_ok) (sorted_of_strict _ R2125.strict)

theorem row2126 : RowHistogram (V2K14MovingAffine16.part9[6]) := by
  let r := V2K14MovingAffine16.part9[6]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2126.groups R2126.strict
  · rw [show r.sourceIndex = 2170 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2126.tape R2126.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2126.groups
      R2126.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2126.weights by decide +kernel]
        exact R2126.endpoints_ok) (sorted_of_strict _ R2126.strict)

theorem row2127 : RowHistogram (V2K14MovingAffine16.part9[7]) := by
  let r := V2K14MovingAffine16.part9[7]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2127.groups R2127.strict
  · rw [show r.sourceIndex = 2171 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2127.tape R2127.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2127.groups
      R2127.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2127.weights by decide +kernel]
        exact R2127.endpoints_ok) (sorted_of_strict _ R2127.strict)

theorem V2K14GroupRows265_covered : ∀ r ∈ V2K14MovingAffine16.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2120
  · exact row2121
  · exact row2122
  · exact row2123
  · exact row2124
  · exact row2125
  · exact row2126
  · exact row2127

end DistinctCycleLengths.V2K14Moving.GroupChecks
