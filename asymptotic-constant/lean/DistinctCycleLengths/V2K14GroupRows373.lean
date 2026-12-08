module
public import DistinctCycleLengths.V2K14GroupRows373Piece0
public import DistinctCycleLengths.V2K14GroupRows373Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows373_covered : ∀ r ∈ V2K14MovingAffine23.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2984
  · exact row2985
  · exact row2986
  · exact row2987
  · exact row2988
  · exact row2989
  · exact row2990
  · exact row2991

end DistinctCycleLengths.V2K14Moving.GroupChecks
