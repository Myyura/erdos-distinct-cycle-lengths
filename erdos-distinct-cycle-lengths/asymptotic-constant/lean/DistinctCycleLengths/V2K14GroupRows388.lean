module
public import DistinctCycleLengths.V2K14GroupRows388Piece0

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows388_covered : ∀ r ∈ V2K14MovingAffine24.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 2 := hi
  interval_cases i
  · exact row3104
  · exact row3105

end DistinctCycleLengths.V2K14Moving.GroupChecks
