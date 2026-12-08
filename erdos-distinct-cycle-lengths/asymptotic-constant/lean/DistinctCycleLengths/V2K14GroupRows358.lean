module
public import DistinctCycleLengths.V2K14GroupRows358Piece0
public import DistinctCycleLengths.V2K14GroupRows358Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows358_covered : ∀ r ∈ V2K14MovingAffine22.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2864
  · exact row2865
  · exact row2866
  · exact row2867
  · exact row2868
  · exact row2869
  · exact row2870
  · exact row2871

end DistinctCycleLengths.V2K14Moving.GroupChecks
