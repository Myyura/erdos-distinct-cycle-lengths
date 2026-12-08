module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def simplexRow20Floor : FloorTable := ⟨[3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279,3279],[[4461],[4461,1182],[4461,1182,1182],[1182,4461],[1182,4461,0,0,1182],[0,0,0,0,0,0,4461],[0,0,0,0,0,0,0,4461],[0,0,0,0,0,0,0,0,4461],[0,0,0,0,0,0,0,0,0,4461],[0,0,1182,0,0,0,4461],[0,0,1182,0,0,0,0,4461],[0,0,0,1182,0,0,0,0,4461],[0,0,0,0,1182,0,0,0,0,4461],[0,0,1182,0,0,0,4461,0,0,0,1182],[0,0,0,1182,0,0,0,0,4461,0,0,0,1182],[0,0,1182,0,0,0,0,4461,0,0,0,1182],[0,0,0,0,1182,0,0,0,0,4461,0,0,0,1182],[0,0,0,0,0,0,1182,0,0,0,4461],[0,0,0,0,0,0,1182,0,0,0,4461,1182],[0,0,0,0,0,0,0,0,1182,0,0,0,4461],[0,0,0,0,0,0,0,0,1182,0,0,1182,4461]]⟩
private theorem simplexRow20Checks : simplexCheck simplexRow20 simplexRow20Floor := by decide +kernel
theorem simplexRow20Head : simplexClear simplexRow20 :=
  simplexCleared (r:=simplexRow20) (c:=simplexRow20Floor) simplexRow20Checks

private def simplexRow21Floor : FloorTable := ⟨[40288,41872,39288,40836,40452,38964,39456,41376,41888],[[42272],[40688,400],[0,0,0,43272],[1436,41724],[0,0,0,0,0,42108],[1724,0,43596],[1232,0,43104,0,4140],[0,348,2220,0,41184],[0,220,1216,0,0,40672]]⟩
private theorem simplexRow21Checks : simplexCheck simplexRow21 simplexRow21Floor := by decide +kernel
theorem simplexRow21Head : simplexClear simplexRow21 :=
  simplexCleared (r:=simplexRow21) (c:=simplexRow21Floor) simplexRow21Checks

private def simplexRow22Floor : FloorTable := ⟨[20344,20200,20344,20344,20200,20200,20344,20344,20200],[[20936],[21080,736],[20936,592,736],[0,0,0,0,20936],[0,0,0,0,0,21080],[0,736,0,0,21080],[0,592,736,0,20936],[0,736,0,0,0,20936],[0,880,736,0,0,21080]]⟩
private theorem simplexRow22Checks : simplexCheck simplexRow22 simplexRow22Floor := by decide +kernel
theorem simplexRow22Head : simplexClear simplexRow22 :=
  simplexCleared (r:=simplexRow22) (c:=simplexRow22Floor) simplexRow22Checks

private def simplexRow23Floor : FloorTable := ⟨[20112,20344,19408,20412,19600,19484,19732,20480,20596],[[21168],[20936,824],[0,0,0,21872],[756,20868],[0,0,0,0,0,21680],[1452,0,21796],[1204,0,21548,0,2064],[0,388,1316,0,20800],[0,1084,952,0,0,20684]]⟩
private theorem simplexRow23Checks : simplexCheck simplexRow23 simplexRow23Floor := by decide +kernel
theorem simplexRow23Head : simplexClear simplexRow23 :=
  simplexCleared (r:=simplexRow23) (c:=simplexRow23Floor) simplexRow23Checks

end DistinctCycleLengths.V2K14Fixed
