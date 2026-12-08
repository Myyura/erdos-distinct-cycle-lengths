module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def simplexRow00Floor : FloorTable := ⟨[1893,1893,1893,1893,1893,1893,1893,1893,1893],[[1977],[1977,84],[1977,84,84],[0,0,0,0,1977],[0,0,0,0,0,1977],[0,84,0,0,1977],[0,84,84,0,1977],[0,84,0,0,0,1977],[0,84,84,0,0,1977]]⟩
private theorem simplexRow00Checks : simplexCheck simplexRow00 simplexRow00Floor := by decide +kernel
theorem simplexRow00Head : simplexClear simplexRow00 :=
  simplexCleared (r:=simplexRow00) (c:=simplexRow00Floor) simplexRow00Checks

private def simplexRow01Floor : FloorTable := ⟨[1857,1857,1857,1857,1857,1857,1857,1857,1857],[[2013],[2013,156],[2013,156,156],[0,0,0,0,2013],[0,0,0,0,0,2013],[0,156,0,0,2013],[0,156,156,0,2013],[0,156,0,0,0,2013],[0,156,156,0,0,2013]]⟩
private theorem simplexRow01Checks : simplexCheck simplexRow01 simplexRow01Floor := by decide +kernel
theorem simplexRow01Head : simplexClear simplexRow01 :=
  simplexCleared (r:=simplexRow01) (c:=simplexRow01Floor) simplexRow01Checks

private def simplexRow02Floor : FloorTable := ⟨[139280,140064,139584,139840,139920,139200,141752,140448,139592,139552,140256,139452,139848,141360,140560,139520,139568,139424,139900,140176,140016],[[190960],[190176,50896],[190656,51376,50592],[51120,190400],[51040,190320,0,0,50480],[0,0,0,0,0,0,191040],[0,0,0,0,0,0,0,188488],[0,0,0,0,0,0,0,0,189792],[0,0,0,0,0,0,0,0,0,190648],[0,0,51488,0,0,0,190688],[0,0,48232,0,0,0,0,189984],[0,0,0,50340,0,0,0,0,190788],[0,0,0,0,50800,0,0,0,0,190392],[0,0,49680,0,0,0,188880,0,0,0,49328],[0,0,0,49232,0,0,0,0,189680,0,0,0,50228],[0,0,48968,0,0,0,0,190720,0,0,0,50464],[0,0,0,0,51080,0,0,0,0,190672,0,0,0,50824],[0,0,0,0,0,0,51264,0,0,0,190816],[0,0,0,0,0,0,50788,0,0,0,190340,50916],[0,0,0,0,0,0,0,0,50612,0,0,0,190064],[0,0,0,0,0,0,0,0,50772,0,0,50048,190224]]⟩
private theorem simplexRow02Checks : simplexCheck simplexRow02 simplexRow02Floor := by decide +kernel
theorem simplexRow02Head : simplexClear simplexRow02 :=
  simplexCleared (r:=simplexRow02) (c:=simplexRow02Floor) simplexRow02Checks

private def simplexRow03Floor : FloorTable := ⟨[3786,3786,3786,3786,3786,3786,3786,3786,3786],[[3954],[3954,168],[3954,168,168],[0,0,0,0,3954],[0,0,0,0,0,3954],[0,168,0,0,3954],[0,168,168,0,3954],[0,168,0,0,0,3954],[0,168,168,0,0,3954]]⟩
private theorem simplexRow03Checks : simplexCheck simplexRow03 simplexRow03Floor := by decide +kernel
theorem simplexRow03Head : simplexClear simplexRow03 :=
  simplexCleared (r:=simplexRow03) (c:=simplexRow03Floor) simplexRow03Checks

end DistinctCycleLengths.V2K14Fixed
