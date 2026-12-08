module
public import DistinctCycleLengths.V2K14GroupRows359Piece0
public import DistinctCycleLengths.V2K14GroupRows359Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows359_covered : ∀ r ∈ V2K14MovingAffine22.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2872
  · exact row2873
  · exact row2874
  · exact row2875
  · exact row2876
  · exact row2877
  · exact row2878
  · exact row2879

end DistinctCycleLengths.V2K14Moving.GroupChecks
