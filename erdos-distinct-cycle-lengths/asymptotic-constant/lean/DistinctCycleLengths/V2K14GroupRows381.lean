module
public import DistinctCycleLengths.V2K14GroupRows381Piece0
public import DistinctCycleLengths.V2K14GroupRows381Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows381_covered : ∀ r ∈ V2K14MovingAffine23.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3048
  · exact row3049
  · exact row3050
  · exact row3051
  · exact row3052
  · exact row3053
  · exact row3054
  · exact row3055

end DistinctCycleLengths.V2K14Moving.GroupChecks
