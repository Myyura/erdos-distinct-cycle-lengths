module
public import DistinctCycleLengths.V2K14GroupRows351Piece0
public import DistinctCycleLengths.V2K14GroupRows351Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows351_covered : ∀ r ∈ V2K14MovingAffine21.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2808
  · exact row2809
  · exact row2810
  · exact row2811
  · exact row2812
  · exact row2813
  · exact row2814
  · exact row2815

end DistinctCycleLengths.V2K14Moving.GroupChecks
