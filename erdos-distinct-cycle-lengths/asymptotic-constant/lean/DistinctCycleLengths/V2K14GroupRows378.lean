module
public import DistinctCycleLengths.V2K14GroupRows378Piece0
public import DistinctCycleLengths.V2K14GroupRows378Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows378_covered : ∀ r ∈ V2K14MovingAffine23.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3024
  · exact row3025
  · exact row3026
  · exact row3027
  · exact row3028
  · exact row3029
  · exact row3030
  · exact row3031

end DistinctCycleLengths.V2K14Moving.GroupChecks
