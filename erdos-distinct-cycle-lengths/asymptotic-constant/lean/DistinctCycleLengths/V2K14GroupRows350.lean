module
public import DistinctCycleLengths.V2K14GroupRows350Piece0
public import DistinctCycleLengths.V2K14GroupRows350Piece1
public import DistinctCycleLengths.V2K14GroupRows350Piece2
public import DistinctCycleLengths.V2K14GroupRows350Piece3
public import DistinctCycleLengths.V2K14GroupRows350Piece4
public import DistinctCycleLengths.V2K14GroupRows350Piece5
public import DistinctCycleLengths.V2K14GroupRows350Piece6
public import DistinctCycleLengths.V2K14GroupRows350Piece7

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows350_covered : ∀ r ∈ V2K14MovingAffine21.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2800
  · exact row2801
  · exact row2802
  · exact row2803
  · exact row2804
  · exact row2805
  · exact row2806
  · exact row2807

end DistinctCycleLengths.V2K14Moving.GroupChecks
