module
public import DistinctCycleLengths.V2K14GroupRows377Piece0
public import DistinctCycleLengths.V2K14GroupRows377Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows377_covered : ∀ r ∈ V2K14MovingAffine23.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3016
  · exact row3017
  · exact row3018
  · exact row3019
  · exact row3020
  · exact row3021
  · exact row3022
  · exact row3023

end DistinctCycleLengths.V2K14Moving.GroupChecks
