module
public import DistinctCycleLengths.V2K14GroupRows383Piece0
public import DistinctCycleLengths.V2K14GroupRows383Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows383_covered : ∀ r ∈ V2K14MovingAffine23.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3064
  · exact row3065
  · exact row3066
  · exact row3067
  · exact row3068
  · exact row3069
  · exact row3070
  · exact row3071

end DistinctCycleLengths.V2K14Moving.GroupChecks
