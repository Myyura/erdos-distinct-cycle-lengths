module
public import DistinctCycleLengths.V2K14GroupRows376Piece0
public import DistinctCycleLengths.V2K14GroupRows376Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows376_covered : ∀ r ∈ V2K14MovingAffine23.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3008
  · exact row3009
  · exact row3010
  · exact row3011
  · exact row3012
  · exact row3013
  · exact row3014
  · exact row3015

end DistinctCycleLengths.V2K14Moving.GroupChecks
