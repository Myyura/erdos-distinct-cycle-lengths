module
public import DistinctCycleLengths.V2K14GroupRows370Piece0
public import DistinctCycleLengths.V2K14GroupRows370Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows370_covered : ∀ r ∈ V2K14MovingAffine23.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2960
  · exact row2961
  · exact row2962
  · exact row2963
  · exact row2964
  · exact row2965
  · exact row2966
  · exact row2967

end DistinctCycleLengths.V2K14Moving.GroupChecks
