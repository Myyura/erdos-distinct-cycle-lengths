module
public import DistinctCycleLengths.V2K14FixedAffine06
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows2Table : List (List (List ℕ)) := [
[[650],[814,174],[620,0,144],[0,587],[102,742,0,0,39],[0,0,0,0,0,0,818],[0,0,0,0,0,0,0,690],[0,43,0,0,746],[0,59,0,0,762,0,218],[0,0,130,0,58,0,602],[30,0,506,0,0,0,34],[0,64,0,0,0,612]],
[[705],[724,139],[616,31,50],[99,684],[104,689,0,0,83],[0,0,0,0,0,0,734],[0,0,0,0,0,0,0,623],[0,134,0,0,740],[0,129,0,0,735,0,185],[0,0,165,0,171,0,721],[105,0,671,0,0,0,115],[0,0,0,0,0,586]],
[[527],[700],[622,0,32],[0,663],[51,814,0,0,187],[0,0,0,0,0,0,703],[0,0,0,0,0,0,0,713],[0,86,0,0,713],[0,189,0,0,816,0,239],[0,0,83,0,93,0,670],[91,0,681,0,0,0,94],[0,86,0,0,0,562]],
[[656],[800,166],[626,0,136],[89,723],[75,709,0,0,142],[0,0,0,0,0,0,608],[0,0,0,0,0,0,0,602],[0,99,0,0,666],[0,121,0,0,688,0,64],[0,0,76,0,134,0,758],[76,0,566],[0,91,0,0,0,672]],
[[660],[798,168],[618,0,126],[99,729],[81,711,0,0,150],[0,0,0,0,0,0,606],[0,0,0,0,0,0,0,602],[0,105,0,0,666],[0,131,0,0,692,0,68],[0,0,82,0,142,0,766],[82,0,574],[0,91,0,0,0,670]],
[[594],[810,114],[761,65,281],[0,610],[54,750,0,0,70],[0,0,0,0,0,0,538],[0,0,0,0,0,0,0,786],[0,0,0,0,630],[0,124,0,0,804,0,144],[0,0,0,0,0,0,618],[206,0,686],[0,50,0,0,0,590]],
[[644],[684,38],[586],[0,591],[32,678],[0,0,0,0,0,0,710],[0,0,0,0,0,0,0,634],[0,0,0,0,606],[0,86,0,0,785,0,101],[0,0,242,0,138,0,822],[100,0,706,0,0,0,126],[0,106,134,0,0,718]],
[[653],[736,99],[684,47,130],[67,704],[48,685,0,0,99],[0,0,0,0,0,0,622],[0,0,0,0,0,0,0,667],[0,0,0,0,576],[0,161,0,0,747,0,33],[0,0,25,0,0,0,693],[65,0,619],[0,29,0,0,0,634]]]
private theorem rows2Entry0 : checks rows2[0] rows2Table[0] := by decide +kernel
private theorem rows2Entry1 : checks rows2[1] rows2Table[1] := by decide +kernel
private theorem rows2Entry2 : checks rows2[2] rows2Table[2] := by decide +kernel
private theorem rows2Entry3 : checks rows2[3] rows2Table[3] := by decide +kernel
private theorem rows2Entry4 : checks rows2[4] rows2Table[4] := by decide +kernel
private theorem rows2Entry5 : checks rows2[5] rows2Table[5] := by decide +kernel
private theorem rows2Entry6 : checks rows2[6] rows2Table[6] := by decide +kernel
private theorem rows2Entry7 : checks rows2[7] rows2Table[7] := by decide +kernel
private theorem rows2ValidGirth : checkList rows2 rows2Table := by
  change (checks rows2[0] rows2Table[0] && (checks rows2[1] rows2Table[1] && (checks rows2[2] rows2Table[2] && (checks rows2[3] rows2Table[3] && (checks rows2[4] rows2Table[4] && (checks rows2[5] rows2Table[5] && (checks rows2[6] rows2Table[6] && (checks rows2[7] rows2Table[7] && true)))))))) = true
  simp only [rows2Entry0,rows2Entry1,rows2Entry2,rows2Entry3,rows2Entry4,rows2Entry5,rows2Entry6,rows2Entry7,Bool.and_self]
theorem rows2Girth : ∀ r ∈ rows2, ∃ t, checks r t := checkList_sound rows2ValidGirth

private def rows3Table : List (List (List ℕ)) := [
[[582],[738,30],[672,0,120],[0,684],[0,695,0,0,89],[0,0,0,0,0,0,727],[0,0,0,0,0,0,0,672],[0,154,0,0,760],[0,59,0,0,665,0,135],[0,0,99,0,132,0,662],[136,0,688,0,0,0,125],[0,41,34,0,0,636]],
[[714],[702,126],[666,90,78],[147,723],[106,682,0,0,115],[0,0,0,0,0,0,658],[0,0,0,0,0,0,0,574],[0,115,0,0,682],[0,139,0,0,706,0,98],[0,0,138,0,162,0,770],[46,0,634,0,0,0,2],[0,58,10,0,0,666]],
[[706],[718,134],[650,66,78],[143,727],[90,674,0,0,111],[0,0,0,0,0,0,658],[0,0,0,0,0,0,0,590],[0,119,0,0,682],[0,131,0,0,694,0,86],[0,0,126,0,150,0,758],[46,0,618],[0,34,0,0,0,650]],
[[694],[742,146],[626,30,78],[137,733],[66,662,0,0,105],[0,0,0,0,0,0,658],[0,0,0,0,0,0,0,614],[0,125,0,0,682],[0,119,0,0,676,0,68],[0,0,108,0,132,0,740],[46,0,594],[0,0,0,0,0,626]],
[[714],[652,76],[650,74,12],[44,620],[178,754,0,0,84],[0,0,0,0,0,0,762],[0,0,0,0,0,0,0,618],[0,136,0,0,806],[0,68,0,0,738,0,254],[0,0,147,0,191,0,675],[20,0,658,0,0,0,130],[0,84,0,0,0,620]],
[[650],[588],[714,74,12],[12,652],[138,778,0,0,140],[0,0,0,0,0,0,698],[0,0,0,0,0,0,0,602],[0,32,0,0,670],[0,60,0,0,698,0,78],[0,0,187,0,159,0,779],[28,0,730,0,0,0,138],[0,76,28,0,0,588]],
[[704],[614,28],[795,209,119],[62,648],[160,746,0,0,104],[0,0,0,0,0,0,640],[0,0,0,0,0,0,0,576],[0,0,0,0,587],[0,108,0,0,750,0,47],[0,0,128,0,75,0,778],[0,0,640],[0,82,0,0,0,626]],
[[598],[718,26],[614,0,42],[0,635],[0,661,0,0,6],[0,0,0,0,0,0,742],[0,0,0,0,0,0,0,652],[0,113,0,0,768],[0,33,0,0,688,0,166],[0,0,120,0,146,0,668],[154,0,726,0,0,0,178],[0,75,140,0,0,704]]]
private theorem rows3Entry0 : checks rows3[0] rows3Table[0] := by decide +kernel
private theorem rows3Entry1 : checks rows3[1] rows3Table[1] := by decide +kernel
private theorem rows3Entry2 : checks rows3[2] rows3Table[2] := by decide +kernel
private theorem rows3Entry3 : checks rows3[3] rows3Table[3] := by decide +kernel
private theorem rows3Entry4 : checks rows3[4] rows3Table[4] := by decide +kernel
private theorem rows3Entry5 : checks rows3[5] rows3Table[5] := by decide +kernel
private theorem rows3Entry6 : checks rows3[6] rows3Table[6] := by decide +kernel
private theorem rows3Entry7 : checks rows3[7] rows3Table[7] := by decide +kernel
private theorem rows3ValidGirth : checkList rows3 rows3Table := by
  change (checks rows3[0] rows3Table[0] && (checks rows3[1] rows3Table[1] && (checks rows3[2] rows3Table[2] && (checks rows3[3] rows3Table[3] && (checks rows3[4] rows3Table[4] && (checks rows3[5] rows3Table[5] && (checks rows3[6] rows3Table[6] && (checks rows3[7] rows3Table[7] && true)))))))) = true
  simp only [rows3Entry0,rows3Entry1,rows3Entry2,rows3Entry3,rows3Entry4,rows3Entry5,rows3Entry6,rows3Entry7,Bool.and_self]
theorem rows3Girth : ∀ r ∈ rows3, ∃ t, checks r t := checkList_sound rows3ValidGirth

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
