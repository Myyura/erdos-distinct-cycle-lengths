module
public import DistinctCycleLengths.V2K14FixedAffine06
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows0Table : List (List (List ℕ)) := [
[[682],[691,83],[838,230,239],[52,660],[104,712,0,0,82],[0,0,0,0,0,0,536],[0,0,0,0,0,0,0,688],[0,18,0,0,648],[0,80,0,0,710,0,68],[0,0,0,0,94,0,736],[63,0,662],[0,86,36,0,0,664]],
[[682],[688,80],[840,232,238],[55,663],[105,713,0,0,86],[0,0,0,0,0,0,537],[0,0,0,0,0,0,0,686],[0,22,0,0,649],[0,79,0,0,706,0,65],[0,0,0,0,93,0,734],[56,0,658],[0,88,33,0,0,665]],
[[656],[741,107],[550,0,1],[0,582],[144,778,0,0,70],[0,0,0,0,0,0,640],[0,0,0,0,0,0,0,816],[0,0,0,0,608],[0,0,0,0,603],[0,0,144,0,112,0,794],[75,0,624],[0,219,65,0,0,731]],
[[664],[745,119],[566,0,21],[0,574],[152,778,0,0,62],[0,0,0,0,0,0,648],[0,0,0,0,0,0,0,812],[0,0,0,0,604],[0,0,0,0,615],[0,0,136,0,92,0,778],[75,0,620],[0,231,73,0,0,743]],
[[668],[747,125],[574,0,31],[0,570],[156,778,0,0,58],[0,0,0,0,0,0,652],[0,0,0,0,0,0,0,810],[0,0,0,0,602],[0,0,0,0,621],[0,0,132,0,82,0,770],[75,0,618],[0,237,77,0,0,749]],
[[670],[748,128],[578,0,36],[0,568],[158,778,0,0,56],[0,0,0,0,0,0,654],[0,0,0,0,0,0,0,809],[0,0,0,0,601],[0,0,0,0,624],[0,0,130,0,77,0,766],[75,0,617],[0,240,79,0,0,752]],
[[676],[751,137],[590,0,51],[0,562],[164,778,0,0,50],[0,0,0,0,0,0,660],[0,0,0,0,0,0,0,806],[0,0,0,0,598],[0,0,0,0,633],[0,0,124,0,62,0,754],[75,0,614],[0,249,85,0,0,761]],
[[526],[762],[586,0,58],[0,679],[91,855,0,0,244],[0,0,0,0,0,0,593],[0,0,0,0,0,0,0,682],[0,11,0,0,622],[0,116,0,0,727,0,59],[0,0,109,0,138,0,806],[44,0,572],[0,231,0,0,0,666]]]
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
[[606],[698,14],[682,0,90],[38,722],[102,786,0,0,218],[0,0,0,0,0,0,637],[0,0,0,0,0,0,0,763],[0,43,0,0,611],[0,0,0,0,565],[0,0,109,0,83,0,762],[52,0,644],[0,267,125,0,0,771]],
[[590],[705,5],[630,0,45],[0,623],[109,809,0,0,142],[0,0,0,0,0,0,708],[0,0,0,0,0,0,0,554],[0,0,0,0,658],[0,135,0,0,802,0,170],[0,0,160,0,110,0,742],[133,0,718,0,0,0,136],[0,125,34,0,0,606]],
[[625],[744,79],[568,0,22],[125,790],[95,760,0,0,260],[0,0,0,0,0,0,636],[0,0,0,0,0,0,0,674],[0,294,0,0,794],[0,20,0,0,520,0,24],[0,0,76,0,234,0,730],[50,0,596],[0,143,0,0,0,673]],
[[735],[682,127],[698,143,90],[75,630],[155,710,0,0,50],[0,0,0,0,0,0,582],[0,0,0,0,0,0,0,606],[0,0,0,0,634],[0,74,0,0,734,0,78],[0,0,38,0,90,0,746],[50,0,658],[0,34,0,0,0,614]],
[[727],[682,119],[698,135,90],[75,638],[155,718,0,0,66],[0,0,0,0,0,0,606],[0,0,0,0,0,0,0,574],[0,14,0,0,666],[0,90,0,0,742,0,118],[0,0,94,0,154,0,778],[66,0,674],[0,10,0,0,0,582]],
[[682],[650,42],[652,44,12],[29,637],[197,805,0,0,152],[0,0,0,0,0,0,714],[0,0,0,0,0,0,0,670],[0,22,0,0,675],[0,0,0,0,619,0,4],[0,0,205,0,166,0,781],[26,0,666,0,0,0,90],[0,199,60,0,0,684]],
[[692],[693,95],[728,130,131],[62,660],[10,608],[0,0,0,0,0,0,612],[0,0,0,0,0,0,0,672],[0,34,0,0,664],[0,157,0,0,787,0,161],[0,0,0,0,14,0,640],[83,0,680,0,0,0,2],[0,60,132,0,0,742]],
[[646],[822,178],[624,0,156],[0,589],[106,750,0,0,49],[0,0,0,0,0,0,816],[0,0,0,0,0,0,0,686],[0,43,0,0,744],[0,59,0,0,760,0,214],[0,0,122,0,50,0,596],[36,0,504,0,0,0,30],[0,76,0,0,0,616]]]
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

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
