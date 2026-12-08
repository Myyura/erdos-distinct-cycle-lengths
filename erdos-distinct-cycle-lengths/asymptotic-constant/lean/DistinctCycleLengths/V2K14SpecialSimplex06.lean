module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def simplexRow24Floor : FloorTable := ⟨[80688,80912,9064,82360,82476,108696,81168,82384,80544,82428,45392,108720],[[84432],[84208,3520],[156056,75368,75144],[0,0,0,0,82760],[0,0,0,0,0,82644],[47360,0,0,56424],[0,1592,0,0,83952],[0,376,0,0,82736,0,0,1568],[0,2100,0,0,0,84576],[0,216,0,0,0,82692,0,2148],[0,0,0,0,38560,39184,0,119728],[47336,0,0,56400]]⟩
private theorem simplexRow24Checks : simplexCheck simplexRow24 simplexRow24Floor := by decide +kernel
theorem simplexRow24Head : simplexClear simplexRow24 :=
  simplexCleared (r:=simplexRow24) (c:=simplexRow24Floor) simplexRow24Checks

private def simplexRow25Floor : FloorTable := ⟨[20120,20344,19408,20412,20008,19484,19732,20480,20596],[[21160],[20936,816],[0,0,0,21872],[748,20868],[0,0,0,0,0,21272],[1452,0,21796],[1204,0,21548,0,2064],[0,388,1316,0,20800],[0,676,952,0,0,20684]]⟩
private theorem simplexRow25Checks : simplexCheck simplexRow25 simplexRow25Floor := by decide +kernel
theorem simplexRow25Head : simplexClear simplexRow25 :=
  simplexCleared (r:=simplexRow25) (c:=simplexRow25Floor) simplexRow25Checks

private def simplexRow26Floor : FloorTable := ⟨[10124,10148,10124,10124,10148,10148,10124,10124,10148],[[10516],[10492,368],[10516,392,368],[0,0,0,0,10516],[0,0,0,0,0,10492],[0,368,0,0,10492],[0,392,368,0,10516],[0,368,0,0,0,10516],[0,344,368,0,0,10492]]⟩
private theorem simplexRow26Checks : simplexCheck simplexRow26 simplexRow26Floor := by decide +kernel
theorem simplexRow26Head : simplexClear simplexRow26 :=
  simplexCleared (r:=simplexRow26) (c:=simplexRow26Floor) simplexRow26Checks

private def simplexRow27Floor : FloorTable := ⟨[6087516,6036258,6035214,5989344,6010566,6035724,5973312,6064590,6043548,6064164,6010050,6008298,5977170,6096186,6052560],[[6593700],[6644958,557442],[6646002,558486,609744],[604356,6691872],[583134,6670650,0,0,681306],[0,0,0,0,0,0,6645492],[671646,0,6707904,0,0,0,672180],[581412,0,0,6616626],[602454,0,0,6637668,0,0,0,0,573078],[0,627708,0,0,6617052],[0,681822,0,0,6671166,0,607002],[0,0,637194,0,608754,0,6672918],[0,693480,0,0,0,6704046],[0,574464,0,0,0,6585030,0,0,0,607860],[0,0,0,564066,618606,0,0,0,6628656]]⟩
private theorem simplexRow27Checks : simplexCheck simplexRow27 simplexRow27Floor := by decide +kernel
theorem simplexRow27Head : simplexClear simplexRow27 :=
  simplexCleared (r:=simplexRow27) (c:=simplexRow27Floor) simplexRow27Checks

end DistinctCycleLengths.V2K14Fixed
