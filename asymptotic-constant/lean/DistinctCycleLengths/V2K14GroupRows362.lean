module
public import DistinctCycleLengths.V2K14GroupRows362Piece0
public import DistinctCycleLengths.V2K14GroupRows362Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows362_covered : ∀ r ∈ V2K14MovingAffine22.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2896
  · exact row2897
  · exact row2898
  · exact row2899
  · exact row2900
  · exact row2901
  · exact row2902
  · exact row2903

end DistinctCycleLengths.V2K14Moving.GroupChecks
