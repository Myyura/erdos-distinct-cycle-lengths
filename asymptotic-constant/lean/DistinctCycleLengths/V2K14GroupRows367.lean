module
public import DistinctCycleLengths.V2K14GroupRows367Piece0
public import DistinctCycleLengths.V2K14GroupRows367Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows367_covered : ∀ r ∈ V2K14MovingAffine22.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2936
  · exact row2937
  · exact row2938
  · exact row2939
  · exact row2940
  · exact row2941
  · exact row2942
  · exact row2943

end DistinctCycleLengths.V2K14Moving.GroupChecks
