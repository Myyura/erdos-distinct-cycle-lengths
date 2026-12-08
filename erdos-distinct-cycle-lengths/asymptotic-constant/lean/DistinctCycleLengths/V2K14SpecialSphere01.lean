module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def sphereRow04Floor : FloorTable := ⟨[756142,509476,728994,840016,753554,862804,797771,751850,600117,842037,668507,827867],[[1259483],[1506149,750007],[1286631,530489,777155],[419467,1175609],[505929,1262071,0,0,422055],[643345,0,1152821],[0,377838,0,0,1217854],[0,423759,0,0,1263775,0,0,466004],[686514,0,177038,1415508],[444594,0,0,1173588,0,573471],[18007,593564,0,747001,0,1347118],[0,0,0,0,389987,519251,0,1187758]]⟩
private theorem sphereRow04Checks : sphereCheck sphereRow04 sphereRow04Floor := by decide +kernel
theorem sphereRow04Head : sphereClear sphereRow04 :=
  sphereCleared (r:=sphereRow04) (c:=sphereRow04Floor) sphereRow04Checks

private def sphereRow05Floor : FloorTable := ⟨[518969,683713,808546,719473,856215,483379,846678,882986,488770],[[1496656],[1331912,812943],[1207079,688110,523366],[777183,1296152,93470],[640441,1159410,0,0,439937],[848533,329564,1532246,39987],[485234,0,1168947,0,685568],[0,413166,649260,0,1132639],[718309,199340,680177,1526855,196798]]⟩
private theorem sphereRow05Checks : sphereCheck sphereRow05 sphereRow05Floor := by decide +kernel
theorem sphereRow05Head : sphereClear sphereRow05 :=
  sphereCleared (r:=sphereRow05) (c:=sphereRow05Floor) sphereRow05Checks

private def sphereRow06Floor : FloorTable := ⟨[701501,809448,785480,749642,727261,740084,732058,889367,953228,793527,754011,577476],[[1314124],[1206177,504676],[1230145,528644,420697],[564482,1265983],[586863,1288364,0,0,538722],[466093,0,1275541],[0,533925,0,0,1283567],[0,376616,0,0,1126258,0,0,394200],[276917,0,0,1062397],[436618,0,0,1222098,0,268870],[0,534353,0,308386,0,1261614],[0,0,0,0,706091,684138,0,1438149]]⟩
private theorem sphereRow06Checks : sphereCheck sphereRow06 sphereRow06Floor := by decide +kernel
theorem sphereRow06Head : sphereClear sphereRow06 :=
  sphereCleared (r:=sphereRow06) (c:=sphereRow06Floor) sphereRow06Checks

private def sphereRow07Floor : FloorTable := ⟨[808852,700227,739019,679022,811123,697961,803569,634020,632557,694090,667883,840110],[[1206773],[1315398,506546],[1276606,467754,576379],[527751,1336603],[395650,1204502,0,0,525480],[617437,0,1317664],[0,533034,0,0,1212056],[0,702583,0,0,1381605,0,0,578036],[644049,0,0,1383068],[582516,0,0,1321535,0,688978],[0,536619,0,715185,0,1347742,21095],[0,0,0,0,371946,507632,0,1175515]]⟩
private theorem sphereRow07Checks : sphereCheck sphereRow07 sphereRow07Floor := by decide +kernel
theorem sphereRow07Head : sphereClear sphereRow07 :=
  sphereCleared (r:=sphereRow07) (c:=sphereRow07Floor) sphereRow07Checks

end DistinctCycleLengths.V2K14Fixed
