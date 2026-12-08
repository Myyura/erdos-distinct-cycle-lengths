module
public import DistinctCycleLengths.V2K14GroupRows372Piece0
public import DistinctCycleLengths.V2K14GroupRows372Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows372_covered : ∀ r ∈ V2K14MovingAffine23.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2976
  · exact row2977
  · exact row2978
  · exact row2979
  · exact row2980
  · exact row2981
  · exact row2982
  · exact row2983

end DistinctCycleLengths.V2K14Moving.GroupChecks
