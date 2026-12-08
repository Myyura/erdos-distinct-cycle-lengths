module
public import DistinctCycleLengths.V2K14GroupRows363Piece0
public import DistinctCycleLengths.V2K14GroupRows363Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows363_covered : ∀ r ∈ V2K14MovingAffine22.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2904
  · exact row2905
  · exact row2906
  · exact row2907
  · exact row2908
  · exact row2909
  · exact row2910
  · exact row2911

end DistinctCycleLengths.V2K14Moving.GroupChecks
