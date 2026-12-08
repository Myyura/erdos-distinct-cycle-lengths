module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def simplexRow04Floor : FloorTable := ⟨[77416,76224,73640,72920,73096,74056,72936,74208,74672,75836,76496,74224,73368,74456,75016,75576,76980,81636,74432,74036,76528],[[87704],[88896,11480],[91480,14064,15256],[14784,92200],[14608,92024,0,0,19104],[0,0,0,0,0,0,91064],[15960,0,92184,0,0,0,18128],[0,0,0,0,0,0,0,0,90912],[0,0,0,0,0,0,0,0,0,90448],[0,16364,0,0,89284],[0,15704,0,0,88624,0,0,0,0,0,12788],[0,0,0,0,0,0,0,0,0,0,0,0,90896],[0,18656,0,0,0,91752,0,0,0,0,0,0,17528],[0,0,0,0,14828,0,0,0,0,0,90664],[0,0,0,0,14268,0,15648,0,0,0,90104],[0,0,15488,0,0,0,89544,0,0,0,15088],[0,0,15204,0,0,0,0,88140],[0,0,10548,0,0,0,0,83484,0,0,0,6504],[0,0,0,0,14192,0,0,13708,0,0,0,90688],[0,0,0,16876,0,0,0,0,91084,0,0,16652],[0,0,0,0,0,15224,0,6956,0,0,0,0,0,88592]]⟩
private theorem simplexRow04Checks : simplexCheck simplexRow04 simplexRow04Floor := by decide +kernel
theorem simplexRow04Head : simplexClear simplexRow04 :=
  simplexCleared (r:=simplexRow04) (c:=simplexRow04Floor) simplexRow04Checks

private def simplexRow05Floor : FloorTable := ⟨[139440,140060,139168,138848,139776,139524,140416,140620,139552,139696,140304,139488,139712,140896,140064,139400,140120,139472,139760,139712,139776],[[190800],[190180,50740],[191072,51632,51012],[51952,191392],[51024,190464,0,0,51616],[0,0,0,0,0,0,190716],[0,0,0,0,0,0,0,189824],[0,0,0,0,0,0,0,0,189620],[0,0,0,0,0,0,0,0,0,190688],[0,0,51020,0,0,0,190544],[0,0,49520,0,0,0,0,189936],[0,0,0,50132,0,0,0,0,190752],[0,0,0,0,50976,0,0,0,0,190528],[0,0,49820,0,0,0,189344,0,0,0,49648],[0,0,0,49556,0,0,0,0,190176,0,0,0,50688],[0,0,50424,0,0,0,0,190840,0,0,0,50536],[0,0,0,0,50568,0,0,0,0,190120,0,0,0,50408],[0,0,0,0,0,0,51072,0,0,0,190768],[0,0,0,0,0,0,50784,0,0,0,190480,51008],[0,0,0,0,0,0,0,0,51040,0,0,0,190528],[0,0,0,0,0,0,0,0,50976,0,0,50752,190464]]⟩
private theorem simplexRow05Checks : simplexCheck simplexRow05 simplexRow05Floor := by decide +kernel
theorem simplexRow05Head : simplexClear simplexRow05 :=
  simplexCleared (r:=simplexRow05) (c:=simplexRow05Floor) simplexRow05Checks

private def simplexRow06Floor : FloorTable := ⟨[3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333,3333],[[4407],[4407,1074],[4407,1074,1074],[1074,4407],[1074,4407,0,0,1074],[0,0,0,0,0,0,4407],[0,0,0,0,0,0,0,4407],[0,0,0,0,0,0,0,0,4407],[0,0,0,0,0,0,0,0,0,4407],[0,0,1074,0,0,0,4407],[0,0,1074,0,0,0,0,4407],[0,0,0,1074,0,0,0,0,4407],[0,0,0,0,1074,0,0,0,0,4407],[0,0,1074,0,0,0,4407,0,0,0,1074],[0,0,0,1074,0,0,0,0,4407,0,0,0,1074],[0,0,1074,0,0,0,0,4407,0,0,0,1074],[0,0,0,0,1074,0,0,0,0,4407,0,0,0,1074],[0,0,0,0,0,0,1074,0,0,0,4407],[0,0,0,0,0,0,1074,0,0,0,4407,1074],[0,0,0,0,0,0,0,0,1074,0,0,0,4407],[0,0,0,0,0,0,0,0,1074,0,0,1074,4407]]⟩
private theorem simplexRow06Checks : simplexCheck simplexRow06 simplexRow06Floor := by decide +kernel
theorem simplexRow06Head : simplexClear simplexRow06 :=
  simplexCleared (r:=simplexRow06) (c:=simplexRow06Floor) simplexRow06Checks

private def simplexRow07Floor : FloorTable := ⟨[80608,83752,79032,81648,80384,77936,78852,83168,84096],[[84512],[81368,760],[0,0,0,86088],[2864,83472],[0,0,0,0,0,84736],[3432,0,87184],[2516,0,86268,0,8332],[0,304,4016,0,81952],[0,640,2172,0,0,81024]]⟩
private theorem simplexRow07Checks : simplexCheck simplexRow07 simplexRow07Floor := by decide +kernel
theorem simplexRow07Head : simplexClear simplexRow07 :=
  simplexCleared (r:=simplexRow07) (c:=simplexRow07Floor) simplexRow07Checks

end DistinctCycleLengths.V2K14Fixed
