module
public import DistinctCycleLengths.V2K14GroupRows357Piece0
public import DistinctCycleLengths.V2K14GroupRows357Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows357_covered : ∀ r ∈ V2K14MovingAffine22.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2856
  · exact row2857
  · exact row2858
  · exact row2859
  · exact row2860
  · exact row2861
  · exact row2862
  · exact row2863

end DistinctCycleLengths.V2K14Moving.GroupChecks
