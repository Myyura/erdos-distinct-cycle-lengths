module
public import DistinctCycleLengths.V2K14GroupRows360Piece0
public import DistinctCycleLengths.V2K14GroupRows360Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows360_covered : ∀ r ∈ V2K14MovingAffine22.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2880
  · exact row2881
  · exact row2882
  · exact row2883
  · exact row2884
  · exact row2885
  · exact row2886
  · exact row2887

end DistinctCycleLengths.V2K14Moving.GroupChecks
