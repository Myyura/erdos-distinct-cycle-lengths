module
public import DistinctCycleLengths.V2K14GroupRows355Piece0
public import DistinctCycleLengths.V2K14GroupRows355Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows355_covered : ∀ r ∈ V2K14MovingAffine22.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2840
  · exact row2841
  · exact row2842
  · exact row2843
  · exact row2844
  · exact row2845
  · exact row2846
  · exact row2847

end DistinctCycleLengths.V2K14Moving.GroupChecks
