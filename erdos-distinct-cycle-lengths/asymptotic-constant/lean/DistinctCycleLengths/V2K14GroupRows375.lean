module
public import DistinctCycleLengths.V2K14GroupRows375Piece0
public import DistinctCycleLengths.V2K14GroupRows375Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows375_covered : ∀ r ∈ V2K14MovingAffine23.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3000
  · exact row3001
  · exact row3002
  · exact row3003
  · exact row3004
  · exact row3005
  · exact row3006
  · exact row3007

end DistinctCycleLengths.V2K14Moving.GroupChecks
