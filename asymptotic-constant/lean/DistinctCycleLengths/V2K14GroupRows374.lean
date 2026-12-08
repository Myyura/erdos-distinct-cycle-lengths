module
public import DistinctCycleLengths.V2K14GroupRows374Piece0
public import DistinctCycleLengths.V2K14GroupRows374Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows374_covered : ∀ r ∈ V2K14MovingAffine23.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2992
  · exact row2993
  · exact row2994
  · exact row2995
  · exact row2996
  · exact row2997
  · exact row2998
  · exact row2999

end DistinctCycleLengths.V2K14Moving.GroupChecks
