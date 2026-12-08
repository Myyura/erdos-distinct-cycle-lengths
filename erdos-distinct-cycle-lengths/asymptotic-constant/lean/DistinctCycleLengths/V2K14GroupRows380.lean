module
public import DistinctCycleLengths.V2K14GroupRows380Piece0
public import DistinctCycleLengths.V2K14GroupRows380Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows380_covered : ∀ r ∈ V2K14MovingAffine23.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3040
  · exact row3041
  · exact row3042
  · exact row3043
  · exact row3044
  · exact row3045
  · exact row3046
  · exact row3047

end DistinctCycleLengths.V2K14Moving.GroupChecks
