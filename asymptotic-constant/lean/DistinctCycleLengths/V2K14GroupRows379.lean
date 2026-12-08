module
public import DistinctCycleLengths.V2K14GroupRows379Piece0
public import DistinctCycleLengths.V2K14GroupRows379Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows379_covered : ∀ r ∈ V2K14MovingAffine23.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3032
  · exact row3033
  · exact row3034
  · exact row3035
  · exact row3036
  · exact row3037
  · exact row3038
  · exact row3039

end DistinctCycleLengths.V2K14Moving.GroupChecks
