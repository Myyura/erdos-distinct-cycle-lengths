module
public import DistinctCycleLengths.V2K14GroupRows371Piece0
public import DistinctCycleLengths.V2K14GroupRows371Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows371_covered : ∀ r ∈ V2K14MovingAffine23.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2968
  · exact row2969
  · exact row2970
  · exact row2971
  · exact row2972
  · exact row2973
  · exact row2974
  · exact row2975

end DistinctCycleLengths.V2K14Moving.GroupChecks
