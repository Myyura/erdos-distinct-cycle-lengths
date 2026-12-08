module
public import DistinctCycleLengths.V2K14GroupRows365Piece0
public import DistinctCycleLengths.V2K14GroupRows365Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows365_covered : ∀ r ∈ V2K14MovingAffine22.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2920
  · exact row2921
  · exact row2922
  · exact row2923
  · exact row2924
  · exact row2925
  · exact row2926
  · exact row2927

end DistinctCycleLengths.V2K14Moving.GroupChecks
