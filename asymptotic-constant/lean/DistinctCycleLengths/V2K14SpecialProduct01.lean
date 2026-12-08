module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def productRow04Floor : FloorTable := ⟨[14229,22915,22927,23039,23033,14203,22927,22907,14195],[[27051],[18365,4136],[0,0,0,18353],[4012,18241],[0,0,0,0,0,18247],[4162,0,27077],[0,0,18353,0,4150],[0,0,4170,0,18373],[4158,0,4158,27085]]⟩
private theorem productRow04Checks : productCheck productRow04 productRow04Floor := by decide +kernel
theorem productRow04Head : productClear productRow04 :=
  productCleared (r:=productRow04) (c:=productRow04Floor) productRow04Checks

private def productRow05Floor : FloorTable := ⟨[971334698,951828492,926466028,963318783,895167466,982455733,954608088,918029193,922930274],[[1044290302],[1063796508,92461810],[0,0,0,1089158972],[80971519,1052306217],[0,0,0,0,0,1120457534],[81340775,0,1033169267],[109188420,0,1061016912,0,78561179],[0,134277024,115140074,0,1097595807],[0,197527260,138086638,0,0,1092694726]]⟩
private theorem productRow05Checks : productCheck productRow05 productRow05Floor := by decide +kernel
theorem productRow05Head : productClear productRow05 :=
  productCleared (r:=productRow05) (c:=productRow05Floor) productRow05Checks

end DistinctCycleLengths.V2K14Fixed
