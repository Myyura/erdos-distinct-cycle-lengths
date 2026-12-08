module
public import DistinctCycleLengths.V2K14GroupRows353Piece0
public import DistinctCycleLengths.V2K14GroupRows353Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows353_covered : ∀ r ∈ V2K14MovingAffine22.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2824
  · exact row2825
  · exact row2826
  · exact row2827
  · exact row2828
  · exact row2829
  · exact row2830
  · exact row2831

end DistinctCycleLengths.V2K14Moving.GroupChecks
