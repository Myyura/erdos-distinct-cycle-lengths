module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def sphereRow08Floor : FloorTable := ⟨[518448,518448,518448,570917,570917,570917],[[489365],[489365],[489365],[0,436896],[0,436896],[0,0,436896]]⟩
private theorem sphereRow08Checks : sphereCheck sphereRow08 sphereRow08Floor := by decide +kernel
theorem sphereRow08Head : sphereClear sphereRow08 :=
  sphereCleared (r:=sphereRow08) (c:=sphereRow08Floor) sphereRow08Checks

private def sphereRow09Floor : FloorTable := ⟨[630804,889442,904236,855814,889962,567834,936837,818631,551312],[[1384821],[1126183,495379],[1111389,480585,221947],[529007,1159811],[494859,1125663,0,0,269849],[558349,0,1447791],[189346,0,1078788,0,510954],[0,341180,629160,0,1196994],[560077,0,527476,1464313]]⟩
private theorem sphereRow09Checks : sphereCheck sphereRow09 sphereRow09Floor := by decide +kernel
theorem sphereRow09Head : sphereClear sphereRow09 :=
  sphereCleared (r:=sphereRow09) (c:=sphereRow09Floor) sphereRow09Checks

private def sphereRow10Floor : FloorTable := ⟨[658268,808201,706936,533607,600109,540372,818286,737667,516408,726988,799200,806919],[[1357357],[1207424,549156],[1308689,650421,500488],[823750,1482018,15549,116814],[757248,1415516,0,50312,881909],[667052,8784,1475253],[5464,663732,0,0,1197339,63623],[469757,0,1277958,0,0,0,737586],[150644,0,958845,0,221178,0,1499217],[0,0,748265,0,10598,0,1288637,772229],[0,0,159645,0,398139,0,700017,1216425],[501770,0,0,1208706,0,0,481718]]⟩
private theorem sphereRow10Checks : sphereCheck sphereRow10 sphereRow10Floor := by decide +kernel
theorem sphereRow10Head : sphereClear sphereRow10 :=
  sphereCleared (r:=sphereRow10) (c:=sphereRow10Floor) sphereRow10Checks

private def sphereRow11Floor : FloorTable := ⟨[1057625,722410,803505,1014193,811331,1128283,743826,1007782,726231,1006118,926987,1060498],[[958000],[1293215,235590],[1212120,154495,489710],[0,1001432],[146669,1204294,0,0,190101],[0,0,0,0,0,0,887342],[0,0,0,0,0,0,0,1271799],[0,0,0,0,1007843],[0,275201,0,0,1289394,0,281612],[0,0,0,0,1725,0,1009507],[366228,0,1088638],[0,143796,28140,0,0,955127]]⟩
private theorem sphereRow11Checks : sphereCheck sphereRow11 sphereRow11Floor := by decide +kernel
theorem sphereRow11Head : sphereClear sphereRow11 :=
  sphereCleared (r:=sphereRow11) (c:=sphereRow11Floor) sphereRow11Checks

end DistinctCycleLengths.V2K14Fixed
