module
public import DistinctCycleLengths.V2K14GroupRows387Piece0
public import DistinctCycleLengths.V2K14GroupRows387Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows387_covered : ∀ r ∈ V2K14MovingAffine24.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3096
  · exact row3097
  · exact row3098
  · exact row3099
  · exact row3100
  · exact row3101
  · exact row3102
  · exact row3103

end DistinctCycleLengths.V2K14Moving.GroupChecks
