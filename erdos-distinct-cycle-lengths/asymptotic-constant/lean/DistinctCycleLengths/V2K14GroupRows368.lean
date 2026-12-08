module
public import DistinctCycleLengths.V2K14GroupRows368Piece0
public import DistinctCycleLengths.V2K14GroupRows368Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows368_covered : ∀ r ∈ V2K14MovingAffine23.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2944
  · exact row2945
  · exact row2946
  · exact row2947
  · exact row2948
  · exact row2949
  · exact row2950
  · exact row2951

end DistinctCycleLengths.V2K14Moving.GroupChecks
