module
public import DistinctCycleLengths.V2K14GroupRows369Piece0
public import DistinctCycleLengths.V2K14GroupRows369Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows369_covered : ∀ r ∈ V2K14MovingAffine23.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2952
  · exact row2953
  · exact row2954
  · exact row2955
  · exact row2956
  · exact row2957
  · exact row2958
  · exact row2959

end DistinctCycleLengths.V2K14Moving.GroupChecks
