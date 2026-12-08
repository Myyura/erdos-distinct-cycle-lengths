module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def simplexRow28Floor : FloorTable := ⟨[604996026,604996026,604996026,604996026,604996026,604996026],[[604378974],[604378974],[604378974],[0,604378974],[0,604378974],[0,0,604378974]]⟩
private theorem simplexRow28Checks : simplexCheck simplexRow28 simplexRow28Floor := by decide +kernel
theorem simplexRow28Head : simplexClear simplexRow28 :=
  simplexCleared (r:=simplexRow28) (c:=simplexRow28Floor) simplexRow28Checks

private def simplexRow29Floor : FloorTable := ⟨[6203190,6192480,553434,6303138,6321354,8344998,6200736,6331956,6222810,6328890,3660372,8346840],[[6478026],[6488736,285546],[12127782,5924592,5935302],[0,0,0,0,6378078],[0,0,0,0,0,6359862],[3782784,0,0,4336218],[0,177342,0,0,6480480],[0,46122,0,0,6349260,0,0,148524],[0,137052,0,0,0,6458406],[0,30972,0,0,0,6352326,0,129516],[0,0,0,0,2820108,2798034,0,9020844],[3780942,0,0,4334376]]⟩
private theorem simplexRow29Checks : simplexCheck simplexRow29 simplexRow29Floor := by decide +kernel
theorem simplexRow29Head : simplexClear simplexRow29 :=
  simplexCleared (r:=simplexRow29) (c:=simplexRow29Floor) simplexRow29Checks

end DistinctCycleLengths.V2K14Fixed
