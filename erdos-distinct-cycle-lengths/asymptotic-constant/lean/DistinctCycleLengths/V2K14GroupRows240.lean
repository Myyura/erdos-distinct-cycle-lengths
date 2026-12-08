module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1920
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence1921
public import DistinctCycleLengths.V2K14LargeTape233
public import DistinctCycleLengths.V2K14GroupEvidence1922
public import DistinctCycleLengths.V2K14GroupEvidence1923
public import DistinctCycleLengths.V2K14LargeTape278
public import DistinctCycleLengths.V2K14GroupEvidence1924
public import DistinctCycleLengths.V2K14GroupEvidence1925
public import DistinctCycleLengths.V2K14GroupEvidence1926
public import DistinctCycleLengths.V2K14GroupEvidence1927
public import DistinctCycleLengths.V2K14LargeTape277

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1920 : RowHistogram (V2K14MovingAffine15.part0[0]) := by
  let r := V2K14MovingAffine15.part0[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1920.groups R1920.strict
  · rw [show r.sourceIndex = 1964 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1920.tape R1920.word (explicit_masks _) R1920.groups
      R1920.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1920.weights by decide +kernel]
        exact R1920.endpoints_ok) (sorted_of_strict _ R1920.strict)

theorem row1921 : RowHistogram (V2K14MovingAffine15.part0[1]) := by
  let r := V2K14MovingAffine15.part0[1]
  let s := (LargeSpectra.data233.complete LargeSpectra.valid233 LargeSpectra.unique233)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1921.groups R1921.strict
  · rw [show r.sourceIndex = 1965 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1921.tape R1921.word (canonical_masks LargeSpectra.data233 LargeSpectra.valid233 LargeSpectra.unique233 LargeSpectra.Tape233.bits LargeSpectra.Tape233.valid) R1921.groups
      R1921.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1921.weights by decide +kernel]
        exact R1921.endpoints_ok) (sorted_of_strict _ R1921.strict)

theorem row1922 : RowHistogram (V2K14MovingAffine15.part0[2]) := by
  let r := V2K14MovingAffine15.part0[2]
  let s := (LargeSpectra.data233.complete LargeSpectra.valid233 LargeSpectra.unique233)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1922.groups R1922.strict
  · rw [show r.sourceIndex = 1966 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1922.tape R1922.word (canonical_masks LargeSpectra.data233 LargeSpectra.valid233 LargeSpectra.unique233 LargeSpectra.Tape233.bits LargeSpectra.Tape233.valid) R1922.groups
      R1922.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1922.weights by decide +kernel]
        exact R1922.endpoints_ok) (sorted_of_strict _ R1922.strict)

theorem row1923 : RowHistogram (V2K14MovingAffine15.part0[3]) := by
  let r := V2K14MovingAffine15.part0[3]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1923.groups R1923.strict
  · rw [show r.sourceIndex = 1967 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1923.tape R1923.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1923.groups
      R1923.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1923.weights by decide +kernel]
        exact R1923.endpoints_ok) (sorted_of_strict _ R1923.strict)

theorem row1924 : RowHistogram (V2K14MovingAffine15.part0[4]) := by
  let r := V2K14MovingAffine15.part0[4]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1924.groups R1924.strict
  · rw [show r.sourceIndex = 1968 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1924.tape R1924.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1924.groups
      R1924.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1924.weights by decide +kernel]
        exact R1924.endpoints_ok) (sorted_of_strict _ R1924.strict)

theorem row1925 : RowHistogram (V2K14MovingAffine15.part0[5]) := by
  let r := V2K14MovingAffine15.part0[5]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1925.groups R1925.strict
  · rw [show r.sourceIndex = 1969 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1925.tape R1925.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1925.groups
      R1925.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1925.weights by decide +kernel]
        exact R1925.endpoints_ok) (sorted_of_strict _ R1925.strict)

theorem row1926 : RowHistogram (V2K14MovingAffine15.part0[6]) := by
  let r := V2K14MovingAffine15.part0[6]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1926.groups R1926.strict
  · rw [show r.sourceIndex = 1970 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1926.tape R1926.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1926.groups
      R1926.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1926.weights by decide +kernel]
        exact R1926.endpoints_ok) (sorted_of_strict _ R1926.strict)

theorem row1927 : RowHistogram (V2K14MovingAffine15.part0[7]) := by
  let r := V2K14MovingAffine15.part0[7]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1927.groups R1927.strict
  · rw [show r.sourceIndex = 1971 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1927.tape R1927.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1927.groups
      R1927.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1927.weights by decide +kernel]
        exact R1927.endpoints_ok) (sorted_of_strict _ R1927.strict)

theorem V2K14GroupRows240_covered : ∀ r ∈ V2K14MovingAffine15.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1920
  · exact row1921
  · exact row1922
  · exact row1923
  · exact row1924
  · exact row1925
  · exact row1926
  · exact row1927

end DistinctCycleLengths.V2K14Moving.GroupChecks
