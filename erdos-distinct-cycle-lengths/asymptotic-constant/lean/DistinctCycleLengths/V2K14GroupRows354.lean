module
public import DistinctCycleLengths.V2K14GroupRows354Piece0
public import DistinctCycleLengths.V2K14GroupRows354Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows354_covered : ∀ r ∈ V2K14MovingAffine22.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2832
  · exact row2833
  · exact row2834
  · exact row2835
  · exact row2836
  · exact row2837
  · exact row2838
  · exact row2839

end DistinctCycleLengths.V2K14Moving.GroupChecks
