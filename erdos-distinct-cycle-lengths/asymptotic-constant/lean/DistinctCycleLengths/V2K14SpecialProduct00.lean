module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def productRow00Floor : FloorTable := ⟨[1250,1108,1147,1268,1357,1288],[[1330],[1472,222],[1433,183,325],[62,1312],[0,1223],[184,24,1292]]⟩
private theorem productRow00Checks : productCheck productRow00 productRow00Floor := by decide +kernel
theorem productRow00Head : productClear productRow00 :=
  productCleared (r:=productRow00) (c:=productRow00Floor) productRow00Checks

private def productRow01Floor : FloorTable := ⟨[14030,22667,22796,22611,22737,14534,23040,23165,14532],[[27250],[18613,4583],[0,0,0,18484],[4639,18669],[0,0,0,0,0,18543],[4079,0,26746],[0,0,18240,0,3706],[0,0,3581,0,18115],[3952,0,3708,26748]]⟩
private theorem productRow01Checks : productCheck productRow01 productRow01Floor := by decide +kernel
theorem productRow01Head : productClear productRow01 :=
  productCleared (r:=productRow01) (c:=productRow01Floor) productRow01Checks

private def productRow02Floor : FloorTable := ⟨[13859,18553,18478,18559,18273,18480,18553,18516,17848,18481,18525,18418,17294,16484,18450],[[27421],[22727,8868],[22802,8943,4249],[8862,22721],[9148,23007,0,0,4448],[0,0,0,0,0,0,22800],[4174,0,22727,0,0,0,4247],[0,4205,0,0,22764],[0,0,4952,0,0,0,23432],[0,4240,0,0,22799,0,0,0,4283],[4277,0,0,22755],[4384,0,0,22862,0,4337],[0,5713,0,5461,0,23986],[0,0,0,0,6280,7502,0,0,24796],[0,0,0,0,0,0,4982,0,6346,22830]]⟩
private theorem productRow02Checks : productCheck productRow02 productRow02Floor := by decide +kernel
theorem productRow02Head : productClear productRow02 :=
  productCleared (r:=productRow02) (c:=productRow02Floor) productRow02Checks

private def productRow03Floor : FloorTable := ⟨[19184,17570,17748,17736,17733,17509,17671,17750,17654,17605,17645,17778,17814,17749,17645],[[22096],[23710,4526],[23532,4348,5962],[4360,23544],[4363,23547,0,0,5811],[0,0,0,0,0,0,23771],[6039,0,23609,0,0,0,6100],[0,5794,0,0,23530],[0,0,6117,0,0,0,23626],[0,5939,0,0,23675,0,0,0,5925],[5887,0,0,23635],[5754,0,0,23502,0,5857],[0,5733,0,5821,0,23466],[0,0,0,0,5781,5717,0,0,23531],[0,0,0,0,0,0,5981,0,5886,23635]]⟩
private theorem productRow03Checks : productCheck productRow03 productRow03Floor := by decide +kernel
theorem productRow03Head : productClear productRow03 :=
  productCleared (r:=productRow03) (c:=productRow03Floor) productRow03Checks

end DistinctCycleLengths.V2K14Fixed
