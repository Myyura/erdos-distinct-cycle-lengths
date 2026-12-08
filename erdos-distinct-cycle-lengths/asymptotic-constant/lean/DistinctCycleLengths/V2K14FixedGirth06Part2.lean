module
public import DistinctCycleLengths.V2K14FixedAffine06
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows4Table : List (List (List ℕ)) := [
[[718],[658,86],[738,166,106],[153,725],[135,707,0,0,142],[0,0,0,0,0,0,634],[0,0,0,0,0,0,0,642],[0,77,0,0,642],[0,181,0,0,746,0,98],[0,0,130,0,138,0,786],[66,0,698,0,0,0,42],[0,19,10,0,0,602]],
[[718],[606,34],[718,146,34],[98,670],[186,758,0,0,138],[0,0,0,0,0,0,610],[0,0,0,0,0,0,0,746],[0,50,0,0,670],[0,0,0,0,596],[0,0,58,0,118,0,738],[0,0,639],[0,174,55,0,0,706]],
[[712],[600,22],[742,164,52],[116,694],[162,740,0,0,144],[0,0,0,0,0,0,610],[0,0,0,0,0,0,0,746],[0,98,0,0,694],[0,12,0,0,608,0,12],[0,0,46,0,130,0,726],[0,0,645],[0,144,49,0,0,694]],
[[620],[637],[620],[76,746],[60,730,0,0,186],[0,0,0,0,0,0,685],[0,0,0,0,0,0,0,642],[0,234,0,0,778],[0,34,0,0,578,0,66],[0,0,213,0,306,0,818],[47,0,700,0,0,0,95],[0,92,62,0,0,652]],
[[632],[655],[632],[64,722],[60,718,0,0,150],[0,0,0,0,0,0,703],[0,0,0,0,0,0,0,636],[0,204,0,0,772],[0,0,0,0,560,0,42],[0,0,225,0,294,0,812],[77,0,712,0,0,0,125],[0,92,86,0,0,664]],
[[679],[718,107],[670,59,98],[115,726],[135,746,0,0,182],[0,0,0,0,0,0,711],[0,0,0,0,0,0,0,690],[0,182,0,0,746],[0,51,0,0,615,0,71],[0,0,83,0,118,0,662],[42,0,614,0,0,0,35],[0,126,0,0,0,670]],
[[770],[782,262],[642,122,134],[150,670],[156,676,0,0,56],[0,0,0,0,0,0,606],[0,0,0,0,0,0,0,463],[0,131,0,0,751],[0,237,0,0,857,0,318],[0,0,91,0,236,0,775],[118,0,626],[0,108,58,0,0,722]],
[[782],[800,292],[654,146,164],[138,646],[156,664,0,0,20],[0,0,0,0,0,0,624],[0,0,0,0,0,0,0,457],[0,101,0,0,745],[0,195,0,0,839,0,294],[0,0,103,0,224,0,769],[148,0,638],[0,108,82,0,0,734]]]
private theorem rows4Entry0 : checks rows4[0] rows4Table[0] := by decide +kernel
private theorem rows4Entry1 : checks rows4[1] rows4Table[1] := by decide +kernel
private theorem rows4Entry2 : checks rows4[2] rows4Table[2] := by decide +kernel
private theorem rows4Entry3 : checks rows4[3] rows4Table[3] := by decide +kernel
private theorem rows4Entry4 : checks rows4[4] rows4Table[4] := by decide +kernel
private theorem rows4Entry5 : checks rows4[5] rows4Table[5] := by decide +kernel
private theorem rows4Entry6 : checks rows4[6] rows4Table[6] := by decide +kernel
private theorem rows4Entry7 : checks rows4[7] rows4Table[7] := by decide +kernel
private theorem rows4ValidGirth : checkList rows4 rows4Table := by
  change (checks rows4[0] rows4Table[0] && (checks rows4[1] rows4Table[1] && (checks rows4[2] rows4Table[2] && (checks rows4[3] rows4Table[3] && (checks rows4[4] rows4Table[4] && (checks rows4[5] rows4Table[5] && (checks rows4[6] rows4Table[6] && (checks rows4[7] rows4Table[7] && true)))))))) = true
  simp only [rows4Entry0,rows4Entry1,rows4Entry2,rows4Entry3,rows4Entry4,rows4Entry5,rows4Entry6,rows4Entry7,Bool.and_self]
theorem rows4Girth : ∀ r ∈ rows4, ∃ t, checks r t := checkList_sound rows4ValidGirth

private def rows5Table : List (List (List ℕ)) := [
[[784],[803,297],[656,150,169],[136,642],[156,662,0,0,14],[0,0,0,0,0,0,627],[0,0,0,0,0,0,0,456],[0,96,0,0,744],[0,188,0,0,836,0,290],[0,0,105,0,222,0,768],[153,0,640],[0,108,86,0,0,736]],
[[735],[703,148],[727,172,140],[212,767],[100,655,0,0,132],[0,0,0,0,0,0,647],[0,0,0,0,0,0,0,671],[0,164,0,0,687],[0,148,0,0,671,0,68],[0,0,44,0,84,0,687],[52,0,639],[0,0,0,0,0,607]],
[[732],[700,142],[724,166,134],[206,764],[94,652,0,0,126],[0,0,0,0,0,0,644],[0,0,0,0,0,0,0,668],[0,158,0,0,684],[0,142,0,0,668,0,62],[0,0,38,0,78,0,684],[46,0,636],[0,0,0,0,0,604]],
[[727],[695,132],[719,156,124],[196,759],[84,647,0,0,116],[0,0,0,0,0,0,639],[0,0,0,0,0,0,0,663],[0,148,0,0,679],[0,132,0,0,663,0,52],[0,0,28,0,68,0,679],[36,0,631],[0,0,0,0,0,599]],
[[724],[692,126],[716,150,118],[190,756],[78,644,0,0,110],[0,0,0,0,0,0,636],[0,0,0,0,0,0,0,660],[0,142,0,0,676],[0,126,0,0,660,0,46],[0,0,22,0,62,0,676],[30,0,628],[0,0,0,0,0,596]],
[[598],[754,62],[678,0,142],[0,614],[38,730,0,0,54],[0,0,0,0,0,0,696],[0,0,0,0,0,0,0,642],[0,32,0,0,708],[0,50,0,0,726,0,144],[0,0,60,0,72,0,654],[83,0,619,0,0,0,25],[0,76,0,0,0,636]],
[[596],[750,56],[676,0,136],[0,612],[36,730,0,0,52],[0,0,0,0,0,0,695],[0,0,0,0,0,0,0,638],[0,27,0,0,705],[0,46,0,0,724,0,139],[0,0,63,0,73,0,658],[82,0,622,0,0,0,27],[0,73,0,0,0,633]],
[[592],[742,44],[672,0,124],[0,608],[32,730,0,0,48],[0,0,0,0,0,0,693],[0,0,0,0,0,0,0,630],[0,17,0,0,699],[0,38,0,0,720,0,129],[0,0,69,0,75,0,666],[80,0,628,0,0,0,31],[0,67,0,0,0,627]]]
private theorem rows5Entry0 : checks rows5[0] rows5Table[0] := by decide +kernel
private theorem rows5Entry1 : checks rows5[1] rows5Table[1] := by decide +kernel
private theorem rows5Entry2 : checks rows5[2] rows5Table[2] := by decide +kernel
private theorem rows5Entry3 : checks rows5[3] rows5Table[3] := by decide +kernel
private theorem rows5Entry4 : checks rows5[4] rows5Table[4] := by decide +kernel
private theorem rows5Entry5 : checks rows5[5] rows5Table[5] := by decide +kernel
private theorem rows5Entry6 : checks rows5[6] rows5Table[6] := by decide +kernel
private theorem rows5Entry7 : checks rows5[7] rows5Table[7] := by decide +kernel
private theorem rows5ValidGirth : checkList rows5 rows5Table := by
  change (checks rows5[0] rows5Table[0] && (checks rows5[1] rows5Table[1] && (checks rows5[2] rows5Table[2] && (checks rows5[3] rows5Table[3] && (checks rows5[4] rows5Table[4] && (checks rows5[5] rows5Table[5] && (checks rows5[6] rows5Table[6] && (checks rows5[7] rows5Table[7] && true)))))))) = true
  simp only [rows5Entry0,rows5Entry1,rows5Entry2,rows5Entry3,rows5Entry4,rows5Entry5,rows5Entry6,rows5Entry7,Bool.and_self]
theorem rows5Girth : ∀ r ∈ rows5, ∃ t, checks r t := checkList_sound rows5ValidGirth

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
