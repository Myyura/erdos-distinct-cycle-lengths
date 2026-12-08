module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1928
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence1929
public import DistinctCycleLengths.V2K14GroupEvidence1930
public import DistinctCycleLengths.V2K14GroupEvidence1931
public import DistinctCycleLengths.V2K14GroupEvidence1932
public import DistinctCycleLengths.V2K14LargeTape278
public import DistinctCycleLengths.V2K14GroupEvidence1933
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence1934
public import DistinctCycleLengths.V2K14LargeTape096
public import DistinctCycleLengths.V2K14GroupEvidence1935

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1928 : RowHistogram (V2K14MovingAffine15.part1[0]) := by
  let r := V2K14MovingAffine15.part1[0]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1928.groups R1928.strict
  · rw [show r.sourceIndex = 1972 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1928.tape R1928.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1928.groups
      R1928.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1928.weights by decide +kernel]
        exact R1928.endpoints_ok) (sorted_of_strict _ R1928.strict)

theorem row1929 : RowHistogram (V2K14MovingAffine15.part1[1]) := by
  let r := V2K14MovingAffine15.part1[1]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1929.groups R1929.strict
  · rw [show r.sourceIndex = 1973 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1929.tape R1929.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1929.groups
      R1929.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1929.weights by decide +kernel]
        exact R1929.endpoints_ok) (sorted_of_strict _ R1929.strict)

theorem row1930 : RowHistogram (V2K14MovingAffine15.part1[2]) := by
  let r := V2K14MovingAffine15.part1[2]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1930.groups R1930.strict
  · rw [show r.sourceIndex = 1974 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1930.tape R1930.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1930.groups
      R1930.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1930.weights by decide +kernel]
        exact R1930.endpoints_ok) (sorted_of_strict _ R1930.strict)

theorem row1931 : RowHistogram (V2K14MovingAffine15.part1[3]) := by
  let r := V2K14MovingAffine15.part1[3]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1931.groups R1931.strict
  · rw [show r.sourceIndex = 1975 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1931.tape R1931.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1931.groups
      R1931.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1931.weights by decide +kernel]
        exact R1931.endpoints_ok) (sorted_of_strict _ R1931.strict)

theorem row1932 : RowHistogram (V2K14MovingAffine15.part1[4]) := by
  let r := V2K14MovingAffine15.part1[4]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1932.groups R1932.strict
  · rw [show r.sourceIndex = 1976 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1932.tape R1932.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1932.groups
      R1932.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1932.weights by decide +kernel]
        exact R1932.endpoints_ok) (sorted_of_strict _ R1932.strict)

theorem row1933 : RowHistogram (V2K14MovingAffine15.part1[5]) := by
  let r := V2K14MovingAffine15.part1[5]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1933.groups R1933.strict
  · rw [show r.sourceIndex = 1977 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1933.tape R1933.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1933.groups
      R1933.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1933.weights by decide +kernel]
        exact R1933.endpoints_ok) (sorted_of_strict _ R1933.strict)

theorem row1934 : RowHistogram (V2K14MovingAffine15.part1[6]) := by
  let r := V2K14MovingAffine15.part1[6]
  let s := (LargeSpectra.data96.complete LargeSpectra.valid96 LargeSpectra.unique96)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1934.groups R1934.strict
  · rw [show r.sourceIndex = 1978 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1934.tape R1934.word (canonical_masks LargeSpectra.data96 LargeSpectra.valid96 LargeSpectra.unique96 LargeSpectra.Tape096.bits LargeSpectra.Tape096.valid) R1934.groups
      R1934.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1934.weights by decide +kernel]
        exact R1934.endpoints_ok) (sorted_of_strict _ R1934.strict)

theorem row1935 : RowHistogram (V2K14MovingAffine15.part1[7]) := by
  let r := V2K14MovingAffine15.part1[7]
  let s := (LargeSpectra.data96.complete LargeSpectra.valid96 LargeSpectra.unique96)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1935.groups R1935.strict
  · rw [show r.sourceIndex = 1979 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1935.tape R1935.word (canonical_masks LargeSpectra.data96 LargeSpectra.valid96 LargeSpectra.unique96 LargeSpectra.Tape096.bits LargeSpectra.Tape096.valid) R1935.groups
      R1935.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1935.weights by decide +kernel]
        exact R1935.endpoints_ok) (sorted_of_strict _ R1935.strict)

theorem V2K14GroupRows241_covered : ∀ r ∈ V2K14MovingAffine15.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1928
  · exact row1929
  · exact row1930
  · exact row1931
  · exact row1932
  · exact row1933
  · exact row1934
  · exact row1935

end DistinctCycleLengths.V2K14Moving.GroupChecks
