module
public import DistinctCycleLengths.V2K14GroupRows382Piece0
public import DistinctCycleLengths.V2K14GroupRows382Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows382_covered : ∀ r ∈ V2K14MovingAffine23.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3056
  · exact row3057
  · exact row3058
  · exact row3059
  · exact row3060
  · exact row3061
  · exact row3062
  · exact row3063

end DistinctCycleLengths.V2K14Moving.GroupChecks
