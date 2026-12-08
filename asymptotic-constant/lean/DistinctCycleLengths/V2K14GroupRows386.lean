module
public import DistinctCycleLengths.V2K14GroupRows386Piece0
public import DistinctCycleLengths.V2K14GroupRows386Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows386_covered : ∀ r ∈ V2K14MovingAffine24.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3088
  · exact row3089
  · exact row3090
  · exact row3091
  · exact row3092
  · exact row3093
  · exact row3094
  · exact row3095

end DistinctCycleLengths.V2K14Moving.GroupChecks
