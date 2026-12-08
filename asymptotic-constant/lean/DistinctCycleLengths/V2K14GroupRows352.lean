module
public import DistinctCycleLengths.V2K14GroupRows352Piece0
public import DistinctCycleLengths.V2K14GroupRows352Piece1

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows352_covered : ∀ r ∈ V2K14MovingAffine22.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2816
  · exact row2817
  · exact row2818
  · exact row2819
  · exact row2820
  · exact row2821
  · exact row2822
  · exact row2823

end DistinctCycleLengths.V2K14Moving.GroupChecks
