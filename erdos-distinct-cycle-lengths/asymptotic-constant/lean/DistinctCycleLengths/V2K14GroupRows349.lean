module
public import DistinctCycleLengths.V2K14GroupRows349Piece0
public import DistinctCycleLengths.V2K14GroupRows349Piece1
public import DistinctCycleLengths.V2K14GroupRows349Piece2
public import DistinctCycleLengths.V2K14GroupRows349Piece3
public import DistinctCycleLengths.V2K14GroupRows349Piece4
public import DistinctCycleLengths.V2K14GroupRows349Piece5
public import DistinctCycleLengths.V2K14GroupRows349Piece6
public import DistinctCycleLengths.V2K14GroupRows349Piece7

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows349_covered : ∀ r ∈ V2K14MovingAffine21.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2792
  · exact row2793
  · exact row2794
  · exact row2795
  · exact row2796
  · exact row2797
  · exact row2798
  · exact row2799

end DistinctCycleLengths.V2K14Moving.GroupChecks
