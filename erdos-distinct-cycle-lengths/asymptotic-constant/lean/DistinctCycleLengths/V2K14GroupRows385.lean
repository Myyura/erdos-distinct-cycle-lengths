module
public import DistinctCycleLengths.V2K14GroupRows385Piece0
public import DistinctCycleLengths.V2K14GroupRows385Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows385_covered : ∀ r ∈ V2K14MovingAffine24.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3080
  · exact row3081
  · exact row3082
  · exact row3083
  · exact row3084
  · exact row3085
  · exact row3086
  · exact row3087

end DistinctCycleLengths.V2K14Moving.GroupChecks
