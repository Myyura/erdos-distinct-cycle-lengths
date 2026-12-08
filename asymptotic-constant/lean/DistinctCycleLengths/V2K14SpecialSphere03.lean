module
public import DistinctCycleLengths.V2K14SpecialGirth

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MeasureTheory Finset Set MetricFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def sphereRow12Floor : FloorTable := ⟨[1074177,891652,751375,861959,856038,854576,872863,874492,675032,1172996,863470,875458],[[941448],[1123973,49796],[1264250,190073,372598],[79489,1153666],[85410,1159587,0,0,297628],[269397,0,1161049],[0,280803,0,0,1142762],[0,279174,0,0,1141133,0,0,268270],[589218,0,0,1340593],[91254,0,0,842629,0,167597],[0,296117,0,477123,0,1152155],[0,0,0,0,267304,276697,0,1140167]]⟩
private theorem sphereRow12Checks : sphereCheck sphereRow12 sphereRow12Floor := by decide +kernel
theorem sphereRow12Head : sphereClear sphereRow12 :=
  sphereCleared (r:=sphereRow12) (c:=sphereRow12Floor) sphereRow12Checks

private def sphereRow13Floor : FloorTable := ⟨[783084,801165,825696,952005,931457,877624,858450,821312,934148,841188,890186,803544],[[1232541],[1214460,431376],[1189929,406845,388764],[280536,1063620],[301084,1084168,0,0,132163],[336836,0,1138001],[0,0,0,0,0,0,0,1157175],[393148,0,1194313,0,0,0,316689],[0,129472,260165,0,1081477],[0,0,296813,0,0,0,1174437],[0,0,247815,0,0,0,1125439,284251],[0,280624,0,0,0,1212081,321895]]⟩
private theorem sphereRow13Checks : sphereCheck sphereRow13 sphereRow13Floor := by decide +kernel
theorem sphereRow13Head : sphereClear sphereRow13 :=
  sphereCleared (r:=sphereRow13) (c:=sphereRow13Floor) sphereRow13Checks

private def sphereRow14Floor : FloorTable := ⟨[903573,805751,844934,926407,884809,797121,801094,777032,773038,753207,879634,760778,773884,803850,842086],[[1112052],[1209874,306301],[1170691,267118,364940],[185645,1089218],[227243,1130816,0,0,204409],[0,0,0,0,0,0,1218504],[408780,0,1214531,0,0,0,417410],[393659,0,0,1238593],[397653,0,0,1242587,0,0,0,0,465555],[0,336011,0,0,1262418],[0,209584,0,0,1135991,0,382784],[0,0,457726,0,501640,0,1254847],[0,356932,0,0,0,1241741],[0,326966,0,0,0,1211775,0,0,0,437891],[0,0,0,396507,293905,0,0,0,1173539]]⟩
private theorem sphereRow14Checks : sphereCheck sphereRow14 sphereRow14Floor := by decide +kernel
theorem sphereRow14Head : sphereClear sphereRow14 :=
  sphereCleared (r:=sphereRow14) (c:=sphereRow14Floor) sphereRow14Checks

private def sphereRow15Floor : FloorTable := ⟨[923424,843473,910238,841990,803891,854407,710313,867200,779067,792781,766820,778596,748554,782679,757374],[[1092201],[1172152,248728],[1105387,181963,261914],[250211,1173635],[288310,1211734,0,0,369744],[0,0,0,0,0,0,1161218],[461839,0,1305312,0,0,0,450905],[238187,0,0,1148425],[326320,0,0,1236558,0,0,0,0,369358],[0,380854,0,0,1222844],[0,406815,0,0,1248805,0,456024],[0,0,382622,0,444248,0,1237029],[0,463180,0,0,0,1267071],[0,429055,0,0,0,1232946,0,0,0,484392],[0,0,0,391051,491431,0,0,0,1258251]]⟩
private theorem sphereRow15Checks : sphereCheck sphereRow15 sphereRow15Floor := by decide +kernel
theorem sphereRow15Head : sphereClear sphereRow15 :=
  sphereCleared (r:=sphereRow15) (c:=sphereRow15Floor) sphereRow15Checks

end DistinctCycleLengths.V2K14Fixed
