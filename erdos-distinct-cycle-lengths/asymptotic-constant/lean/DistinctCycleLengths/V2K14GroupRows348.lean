module
public import DistinctCycleLengths.V2K14GroupRows348Piece0
public import DistinctCycleLengths.V2K14GroupRows348Piece1
public import DistinctCycleLengths.V2K14GroupRows348Piece2
public import DistinctCycleLengths.V2K14GroupRows348Piece3
public import DistinctCycleLengths.V2K14GroupRows348Piece4
public import DistinctCycleLengths.V2K14GroupRows348Piece5
public import DistinctCycleLengths.V2K14GroupRows348Piece6
public import DistinctCycleLengths.V2K14GroupRows348Piece7

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem V2K14GroupRows348_covered : ∀ r ∈ V2K14MovingAffine21.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2784
  · exact row2785
  · exact row2786
  · exact row2787
  · exact row2788
  · exact row2789
  · exact row2790
  · exact row2791

end DistinctCycleLengths.V2K14Moving.GroupChecks
