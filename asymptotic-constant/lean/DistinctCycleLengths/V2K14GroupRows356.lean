module
public import DistinctCycleLengths.V2K14GroupRows356Piece0
public import DistinctCycleLengths.V2K14GroupRows356Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows356_covered : ∀ r ∈ V2K14MovingAffine22.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2848
  · exact row2849
  · exact row2850
  · exact row2851
  · exact row2852
  · exact row2853
  · exact row2854
  · exact row2855

end DistinctCycleLengths.V2K14Moving.GroupChecks
