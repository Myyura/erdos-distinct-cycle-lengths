module
public import DistinctCycleLengths.V2K14GroupRows384Piece0
public import DistinctCycleLengths.V2K14GroupRows384Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows384_covered : ∀ r ∈ V2K14MovingAffine24.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row3072
  · exact row3073
  · exact row3074
  · exact row3075
  · exact row3076
  · exact row3077
  · exact row3078
  · exact row3079

end DistinctCycleLengths.V2K14Moving.GroupChecks
