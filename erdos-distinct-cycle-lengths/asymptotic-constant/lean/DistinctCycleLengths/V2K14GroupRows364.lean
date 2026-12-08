module
public import DistinctCycleLengths.V2K14GroupRows364Piece0
public import DistinctCycleLengths.V2K14GroupRows364Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows364_covered : ∀ r ∈ V2K14MovingAffine22.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2912
  · exact row2913
  · exact row2914
  · exact row2915
  · exact row2916
  · exact row2917
  · exact row2918
  · exact row2919

end DistinctCycleLengths.V2K14Moving.GroupChecks
