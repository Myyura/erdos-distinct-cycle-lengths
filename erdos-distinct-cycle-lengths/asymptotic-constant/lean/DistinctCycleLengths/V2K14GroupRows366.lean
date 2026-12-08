module
public import DistinctCycleLengths.V2K14GroupRows366Piece0
public import DistinctCycleLengths.V2K14GroupRows366Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows366_covered : ∀ r ∈ V2K14MovingAffine22.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2928
  · exact row2929
  · exact row2930
  · exact row2931
  · exact row2932
  · exact row2933
  · exact row2934
  · exact row2935

end DistinctCycleLengths.V2K14Moving.GroupChecks
