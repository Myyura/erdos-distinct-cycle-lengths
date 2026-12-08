module
public import DistinctCycleLengths.V2K14FixedAffine06
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows6Table : List (List (List ℕ)) := [
[[588],[734,32],[668,0,112],[0,604],[28,730,0,0,44],[0,0,0,0,0,0,691],[0,0,0,0,0,0,0,622],[0,7,0,0,693],[0,30,0,0,716,0,119],[0,0,75,0,77,0,674],[78,0,634,0,0,0,35],[0,61,0,0,0,621]],
[[794],[816,320],[598,102,124],[245,741],[59,555,0,0,6],[0,0,0,0,0,0,646],[0,0,0,0,0,0,0,666],[0,97,0,0,646],[0,253,0,0,802,0,158],[0,0,66,0,66,0,710],[172,0,646,0,0,0,2],[0,0,0,0,0,630]],
[[794],[796,300],[618,122,124],[235,731],[29,525],[0,0,0,0,0,0,666],[0,0,0,0,0,0,0,666],[0,47,0,0,606],[0,283,0,0,842,0,158],[0,0,106,0,46,0,730],[172,0,666,0,0,0,42],[0,0,26,0,0,650]],
[[618],[730,58],[604,0,44],[0,630],[94,766,0,0,106],[0,0,0,0,0,0,708],[0,0,0,0,0,0,0,650],[0,0,0,0,602],[0,90,0,0,750,0,62],[0,0,206,0,100,0,788],[68,0,628,0,0,0,46],[0,88,0,0,0,612]],
[[618],[726,54],[608,0,44],[0,628],[88,760,0,0,98],[0,0,0,0,0,0,712],[0,0,0,0,0,0,0,650],[0,0,0,0,594],[0,96,0,0,758,0,62],[0,0,214,0,96,0,792],[68,0,632,0,0,0,54],[0,86,0,0,0,616]],
[[732],[784,226],[630,72,124],[136,694],[106,664,0,0,68],[0,0,0,0,0,0,680],[0,0,0,0,0,0,0,653],[0,114,0,0,710],[0,112,0,0,708,0,128],[0,0,110,0,140,0,720],[24,0,530],[0,0,0,0,0,614]],
[[738],[786,234],[634,82,130],[134,686],[114,666,0,0,62],[0,0,0,0,0,0,682],[0,0,0,0,0,0,0,651],[0,98,0,0,702],[0,110,0,0,714,0,126],[0,0,114,0,134,0,722],[26,0,530],[0,0,0,0,0,618]],
[[618],[714,42],[666,0,90],[0,586],[26,698],[0,0,0,0,0,0,634],[0,0,0,0,0,0,0,730],[0,0,0,0,650],[0,0,0,0,698,0,58],[0,0,26,0,42,0,682],[106,0,682,0,0,0,26],[0,186,170,0,0,778]]]
private theorem rows6Entry0 : checks rows6[0] rows6Table[0] := by decide +kernel
private theorem rows6Entry1 : checks rows6[1] rows6Table[1] := by decide +kernel
private theorem rows6Entry2 : checks rows6[2] rows6Table[2] := by decide +kernel
private theorem rows6Entry3 : checks rows6[3] rows6Table[3] := by decide +kernel
private theorem rows6Entry4 : checks rows6[4] rows6Table[4] := by decide +kernel
private theorem rows6Entry5 : checks rows6[5] rows6Table[5] := by decide +kernel
private theorem rows6Entry6 : checks rows6[6] rows6Table[6] := by decide +kernel
private theorem rows6Entry7 : checks rows6[7] rows6Table[7] := by decide +kernel
private theorem rows6ValidGirth : checkList rows6 rows6Table := by
  change (checks rows6[0] rows6Table[0] && (checks rows6[1] rows6Table[1] && (checks rows6[2] rows6Table[2] && (checks rows6[3] rows6Table[3] && (checks rows6[4] rows6Table[4] && (checks rows6[5] rows6Table[5] && (checks rows6[6] rows6Table[6] && (checks rows6[7] rows6Table[7] && true)))))))) = true
  simp only [rows6Entry0,rows6Entry1,rows6Entry2,rows6Entry3,rows6Entry4,rows6Entry5,rows6Entry6,rows6Entry7,Bool.and_self]
theorem rows6Girth : ∀ r ∈ rows6, ∃ t, checks r t := checkList_sound rows6ValidGirth

private def rows7Table : List (List (List ℕ)) := [
[[617],[713,40],[665,0,88],[0,585],[24,697],[0,0,0,0,0,0,633],[0,0,0,0,0,0,0,729],[0,0,0,0,649],[0,0,0,0,697,0,56],[0,0,24,0,40,0,681],[104,0,681,0,0,0,24],[0,184,168,0,0,777]],
[[650],[746,106],[798,158,254],[0,621],[106,746,0,0,77],[0,0,0,0,0,0,587],[0,0,0,0,0,0,0,732],[0,0,0,0,602],[0,13,0,0,682],[0,0,27,0,42,0,730],[90,0,634],[0,158,46,0,0,702]],
[[642],[746,98],[806,158,262],[0,627],[98,746,0,0,83],[0,0,0,0,0,0,589],[0,0,0,0,0,0,0,736],[0,0,0,0,600],[0,15,0,0,678],[0,0,21,0,32,0,722],[82,0,626],[0,166,46,0,0,710]],
[[646],[646,2],[646,2,2],[0,0,0,0,646],[288,932,0,0,288],[288,0,932],[288,0,0,932],[0,322,0,0,0,680],[0,322,0,0,0,680,0,0,70],[0,0,0,0,0,0,0,0,0,0,680],[0,0,322,0,0,0,680,0,0,0,70],[0,0,0,322,0,0,0,680],[0,0,0,322,0,0,0,680,0,0,0,0,70],[0,2,0,0,646],[0,2,2,0,646],[0,0,0,0,0,62,0,0,672],[0,0,0,0,0,62,0,0,672,0,54],[0,0,0,0,0,0,62,0,54,0,672],[0,0,0,0,0,62,0,0,0,672],[0,0,0,0,0,62,0,0,0,672,0,0,0,54],[0,0,0,0,0,0,0,62,54,0,0,0,672]],
[[692],[692,94],[692,94,94],[0,0,0,0,692],[331,929,0,0,331],[331,0,929],[331,0,0,929],[0,272,0,0,0,633],[0,272,0,0,0,633],[0,0,0,0,0,0,0,0,0,0,633],[0,0,272,0,0,0,633],[0,0,0,272,0,0,0,633],[0,0,0,272,0,0,0,633],[0,94,0,0,692],[0,94,94,0,692],[0,0,0,0,0,39,0,0,696],[0,0,0,0,0,39,0,0,696,0,102],[0,0,0,0,0,0,39,0,102,0,696],[0,0,0,0,0,39,0,0,0,696],[0,0,0,0,0,39,0,0,0,696,0,0,0,102],[0,0,0,0,0,0,0,39,102,0,0,0,696]],
[[680],[680,70],[680,70,70],[0,0,0,0,680],[230,840,0,0,230],[230,0,840],[230,0,0,840],[0,314,0,0,0,764],[0,314,0,0,0,764,0,0,238],[0,0,0,0,0,0,0,0,0,0,764],[0,0,314,0,0,0,764,0,0,0,238],[0,0,0,314,0,0,0,764],[0,0,0,314,0,0,0,764,0,0,0,0,238],[0,70,0,0,680],[0,70,70,0,680],[0,0,0,0,0,97,0,0,623],[0,0,0,0,0,97,0,0,623],[0,0,0,0,0,0,97,0,0,0,623],[0,0,0,0,0,97,0,0,0,623],[0,0,0,0,0,97,0,0,0,623],[0,0,0,0,0,0,0,97,0,0,0,0,623]],
[[682],[682,74],[682,74,74],[0,0,0,0,682],[282,890,0,0,282],[282,0,890],[282,0,0,890],[0,0,0,0,0,0,0,0,667],[0,0,0,0,0,0,0,0,0,667],[0,74,0,0,682],[0,74,74,0,682],[0,0,0,0,0,44,0,0,667],[0,0,0,0,0,44,44,0,667],[0,0,0,0,0,44,0,0,0,667],[0,0,0,0,0,44,44,0,0,667]],
[[654],[654,18],[654,18,18],[0,0,0,0,654],[298,934,0,0,298],[298,0,934],[298,0,0,934],[0,292,0,0,0,648],[0,292,0,0,0,648,0,0,6],[0,0,0,0,0,0,0,0,0,0,648],[0,0,292,0,0,0,648,0,0,0,6],[0,0,0,292,0,0,0,648],[0,0,0,292,0,0,0,648,0,0,0,0,6],[0,18,0,0,654],[0,18,18,0,654],[0,0,0,0,0,70,0,0,712],[0,0,0,0,0,70,0,0,712,0,134],[0,0,0,0,0,0,70,0,134,0,712],[0,0,0,0,0,70,0,0,0,712],[0,0,0,0,0,70,0,0,0,712,0,0,0,134],[0,0,0,0,0,0,0,70,134,0,0,0,712]]]
private theorem rows7Entry0 : checks rows7[0] rows7Table[0] := by decide +kernel
private theorem rows7Entry1 : checks rows7[1] rows7Table[1] := by decide +kernel
private theorem rows7Entry2 : checks rows7[2] rows7Table[2] := by decide +kernel
private theorem rows7Entry3 : checks rows7[3] rows7Table[3] := by decide +kernel
private theorem rows7Entry4 : checks rows7[4] rows7Table[4] := by decide +kernel
private theorem rows7Entry5 : checks rows7[5] rows7Table[5] := by decide +kernel
private theorem rows7Entry6 : checks rows7[6] rows7Table[6] := by decide +kernel
private theorem rows7Entry7 : checks rows7[7] rows7Table[7] := by decide +kernel
private theorem rows7ValidGirth : checkList rows7 rows7Table := by
  change (checks rows7[0] rows7Table[0] && (checks rows7[1] rows7Table[1] && (checks rows7[2] rows7Table[2] && (checks rows7[3] rows7Table[3] && (checks rows7[4] rows7Table[4] && (checks rows7[5] rows7Table[5] && (checks rows7[6] rows7Table[6] && (checks rows7[7] rows7Table[7] && true)))))))) = true
  simp only [rows7Entry0,rows7Entry1,rows7Entry2,rows7Entry3,rows7Entry4,rows7Entry5,rows7Entry6,rows7Entry7,Bool.and_self]
theorem rows7Girth : ∀ r ∈ rows7, ∃ t, checks r t := checkList_sound rows7ValidGirth

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine06
