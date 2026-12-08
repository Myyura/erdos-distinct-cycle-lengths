module
public import DistinctCycleLengths.V2K14FixedAffine04
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine04
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows0Table : List (List (List ℕ)) := [
[[1661],[1409,490],[1409,490,238],[490,1409],[497,1416,0,0,245],[0,0,0,0,0,0,1409],[238,0,1409,0,0,0,238],[0,238,0,0,1409],[0,0,270,0,0,0,1441],[0,238,0,0,1409,0,0,0,238],[238,0,0,1409],[238,0,0,1409,0,238],[0,292,0,285,0,1456],[0,0,0,0,366,413,0,0,1537],[0,0,0,0,0,0,270,0,366,1409]],
[[1364],[1620,404],[1428,212,468],[196,1412],[118,1334,0,0,166],[0,0,0,0,0,0,1332],[372,0,1332,0,0,0,84],[180,0,0,1332],[180,0,0,1332,0,0,0,0,84],[0,196,0,0,1364],[0,212,0,0,1380,0,164],[0,0,148,0,180,0,1396],[0,86,0,0,0,1332],[0,22,0,0,0,1268,0,0,0,20],[0,0,0,89,137,0,0,0,1337]],
[[1796],[1316,532],[1316,532,52],[454,1238],[532,1316],[0,0,0,0,0,0,1316],[9,0,1273,0,0,0,9],[100,0,0,1364],[55,0,0,1319,0,0,0,0,103],[0,0,0,0,1284],[0,70,0,0,1412,0,116],[0,0,0,0,0,0,1252],[0,52,0,0,0,1316],[0,84,0,0,0,1348,0,0,0,84],[0,0,0,548,596,0,0,0,1764]],
[[1794],[1314,528],[1314,528,48],[456,1242],[528,1314],[0,0,0,0,0,0,1314],[17,0,1283,0,0,0,17],[90,0,0,1356],[59,0,0,1325,0,0,0,0,101],[0,0,0,0,1282],[0,72,0,0,1410,0,112],[0,0,0,0,0,0,1250],[0,48,0,0,0,1314],[0,80,0,0,0,1346,0,0,0,80],[0,0,0,538,592,0,0,0,1762]],
[[1790],[1310,520],[1310,520,40],[460,1250],[520,1310],[0,0,0,0,0,0,1310],[33,0,1303,0,0,0,33],[70,0,0,1340],[67,0,0,1337,0,0,0,0,97],[0,0,0,0,1278],[0,76,0,0,1406,0,104],[0,0,0,0,0,0,1246],[0,40,0,0,0,1310],[0,72,0,0,0,1342,0,0,0,72],[0,0,0,518,584,0,0,0,1758]],
[[922],[1423],[1423,0,266],[0,1423],[0,1423,0,0,266],[0,0,0,0,0,0,1423],[266,0,1423,0,0,0,266],[250,0,0,1407],[218,0,0,1375,0,0,0,0,202],[0,266,0,0,1423],[0,266,0,0,1423,0,266],[0,0,266,0,266,0,1423],[0,255,0,0,0,1412],[0,266,0,0,0,1423,0,0,0,255],[0,0,0,250,266,0,0,0,1423]],
[[1575],[1575,570],[1575,570,570],[330,1335],[346,1351,0,0,106],[0,0,0,0,0,0,1287],[269,0,1274],[291,0,0,1296],[323,0,0,1328,0,0,0,0,44],[0,69,0,0,1314],[0,42,0,0,1287,0,21],[0,0,0,0,21,0,1287],[0,58,0,0,0,1287],[0,58,0,0,0,1287],[0,0,0,144,135,0,0,0,1428]],
[[1573],[1573,566],[1573,566,566],[326,1333],[342,1349,0,0,102],[0,0,0,0,0,0,1285],[263,0,1270],[281,0,0,1288],[325,0,0,1332,0,0,0,0,40],[0,69,0,0,1316],[0,38,0,0,1285,0,21],[0,0,0,0,21,0,1285],[0,54,0,0,0,1285],[0,54,0,0,0,1285],[0,0,0,136,133,0,0,0,1428]]]
private theorem rows0Entry0 : checks rows0[0] rows0Table[0] := by decide +kernel
private theorem rows0Entry1 : checks rows0[1] rows0Table[1] := by decide +kernel
private theorem rows0Entry2 : checks rows0[2] rows0Table[2] := by decide +kernel
private theorem rows0Entry3 : checks rows0[3] rows0Table[3] := by decide +kernel
private theorem rows0Entry4 : checks rows0[4] rows0Table[4] := by decide +kernel
private theorem rows0Entry5 : checks rows0[5] rows0Table[5] := by decide +kernel
private theorem rows0Entry6 : checks rows0[6] rows0Table[6] := by decide +kernel
private theorem rows0Entry7 : checks rows0[7] rows0Table[7] := by decide +kernel
private theorem rows0ValidGirth : checkList rows0 rows0Table := by
  change (checks rows0[0] rows0Table[0] && (checks rows0[1] rows0Table[1] && (checks rows0[2] rows0Table[2] && (checks rows0[3] rows0Table[3] && (checks rows0[4] rows0Table[4] && (checks rows0[5] rows0Table[5] && (checks rows0[6] rows0Table[6] && (checks rows0[7] rows0Table[7] && true)))))))) = true
  simp only [rows0Entry0,rows0Entry1,rows0Entry2,rows0Entry3,rows0Entry4,rows0Entry5,rows0Entry6,rows0Entry7,Bool.and_self]
theorem rows0Girth : ∀ r ∈ rows0, ∃ t, checks r t := checkList_sound rows0ValidGirth

private def rows1Table : List (List (List ℕ)) := [
[[1616],[1335,371],[1335,371,90],[371,1335],[371,1335,0,0,90],[90,0,1335],[0,90,0,0,1335],[0,58,0,0,1303,0,0,58],[90,0,0,1335],[90,0,0,1335,0,90],[0,90,0,90,0,1335],[0,0,0,0,90,90,0,1335]],
[[798],[1278],[1278],[0,1259],[0,1278],[214,195,1516]],
[[1344],[1294,58],[1310,74,24],[67,1303],[42,1278,1],[0,0,843]],
[[1348],[1311,79],[1302,70,33],[76,1308],[45,1277,5],[0,0,844]],
[[369],[368,92],[368,92,91],[92,368],[92,368,0,0,91],[91,0,368],[0,91,0,0,368],[92,0,369,0,0,0,92],[0,0,92,0,0,0,369],[0,0,91,0,0,0,368,92],[0,0,0,0,91,0,92,368],[80,0,0,357,0,0,80]],
[[369],[366,90],[366,90,87],[90,366],[90,366,0,0,87],[87,0,366],[0,87,0,0,366],[90,0,369,0,0,0,90],[0,0,90,0,0,0,369],[0,0,87,0,0,0,366,90],[0,0,0,0,87,0,90,366],[78,0,0,357,0,0,78]],
[[1420],[1404,244],[1428,268,252],[178,1338],[268,1428,0,0,186],[252,0,1428],[0,0,0,0,0,0,0,1428],[0,186,0,0,1428],[0,0,0,0,0,0,0,0,0,1428],[244,0,1420,0,0,0,268],[0,0,268,0,0,0,1420],[0,0,276,0,0,0,1428,0,268],[0,0,0,0,276,0,268,0,1428],[0,0,0,268,0,0,268,1420],[268,0,0,1420,0,0,0,268]],
[[1428],[1395,243],[1422,270,237],[192,1344],[270,1422,0,0,186],[237,0,1422],[0,0,0,0,0,0,0,1422],[0,186,0,0,1422],[0,0,0,0,0,0,0,0,0,1422],[243,0,1428,0,0,0,270],[0,0,270,0,0,0,1428],[0,0,264,0,0,0,1422,0,270],[0,0,0,0,264,0,270,0,1422],[0,0,0,270,0,0,270,1428],[270,0,0,1428,0,0,0,270]]]
private theorem rows1Entry0 : checks rows1[0] rows1Table[0] := by decide +kernel
private theorem rows1Entry1 : checks rows1[1] rows1Table[1] := by decide +kernel
private theorem rows1Entry2 : checks rows1[2] rows1Table[2] := by decide +kernel
private theorem rows1Entry3 : checks rows1[3] rows1Table[3] := by decide +kernel
private theorem rows1Entry4 : checks rows1[4] rows1Table[4] := by decide +kernel
private theorem rows1Entry5 : checks rows1[5] rows1Table[5] := by decide +kernel
private theorem rows1Entry6 : checks rows1[6] rows1Table[6] := by decide +kernel
private theorem rows1Entry7 : checks rows1[7] rows1Table[7] := by decide +kernel
private theorem rows1ValidGirth : checkList rows1 rows1Table := by
  change (checks rows1[0] rows1Table[0] && (checks rows1[1] rows1Table[1] && (checks rows1[2] rows1Table[2] && (checks rows1[3] rows1Table[3] && (checks rows1[4] rows1Table[4] && (checks rows1[5] rows1Table[5] && (checks rows1[6] rows1Table[6] && (checks rows1[7] rows1Table[7] && true)))))))) = true
  simp only [rows1Entry0,rows1Entry1,rows1Entry2,rows1Entry3,rows1Entry4,rows1Entry5,rows1Entry6,rows1Entry7,Bool.and_self]
theorem rows1Girth : ∀ r ∈ rows1, ∃ t, checks r t := checkList_sound rows1ValidGirth

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine04
