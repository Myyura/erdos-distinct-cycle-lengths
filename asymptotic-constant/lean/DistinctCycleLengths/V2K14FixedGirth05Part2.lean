module
public import DistinctCycleLengths.V2K14FixedAffine05
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine05
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows4Table : List (List (List ℕ)) := [
[[754],[726,190],[728,192,164],[109,645],[93,629],[0,0,0,0,0,0,622],[0,0,0,0,0,0,0,635],[0,21,0,0,666],[0,171,0,0,816,0,192],[0,0,36,0,80,0,704],[46,0,610],[0,0,0,0,0,630]],
[[682],[689,81],[702,94,101],[0,594],[140,748,0,0,52],[0,0,0,0,0,0,622],[0,0,0,0,0,0,0,734],[0,0,0,0,641],[0,0,0,0,684,0,35],[0,0,21,0,40,0,689],[17,0,618],[0,204,74,0,0,746]],
[[682],[683,75],[708,100,101],[0,598],[136,744,0,0,52],[0,0,0,0,0,0,614],[0,0,0,0,0,0,0,736],[0,0,0,0,635],[0,0,0,0,680,0,25],[0,0,7,0,28,0,683],[11,0,618],[0,200,74,0,0,746]],
[[574],[747,31],[627,0,84],[0,658],[70,786,0,0,154],[0,0,0,0,0,0,590],[0,0,0,0,0,0,0,674],[0,0,0,0,626],[0,154,0,0,786,0,122],[0,0,118,0,154,0,818],[116,0,659],[0,122,0,0,0,626]],
[[684],[739,133],[594,0,43],[16,622],[76,682,0,0,14],[0,0,0,0,0,0,684],[0,0,0,0,0,0,0,642],[0,0,0,0,652],[0,50,0,0,718,0,80],[0,0,52,0,20,0,658],[123,0,674,0,0,0,68],[0,58,50,0,0,666]],
[[700],[747,157],[594,4,51],[64,654],[92,682,0,0,46],[0,0,0,0,0,0,700],[0,0,0,0,0,0,0,618],[0,32,0,0,668],[0,114,0,0,750,0,128],[0,0,68,0,36,0,658],[123,0,666,0,0,0,76],[0,26,10,0,0,634]],
[[704],[749,163],[594,8,53],[76,662],[96,682,0,0,54],[0,0,0,0,0,0,704],[0,0,0,0,0,0,0,612],[0,44,0,0,672],[0,130,0,0,758,0,140],[0,0,72,0,40,0,658],[123,0,664,0,0,0,78],[0,18,0,0,0,626]],
[[708],[686,104],[714,132,110],[132,714],[233,815,0,0,239],[0,0,0,0,0,0,697],[0,0,0,0,0,0,0,562],[0,159,0,0,735],[0,52,0,0,628,0,73],[0,0,184,0,222,0,777],[46,0,650,0,0,0,57],[0,105,0,0,0,580]]]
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
[[706],[682,98],[718,134,110],[130,714],[230,814,0,0,238],[0,0,0,0,0,0,694],[0,0,0,0,0,0,0,564],[0,158,0,0,734],[0,50,0,0,626,0,70],[0,0,178,0,218,0,774],[46,0,654,0,0,0,58],[0,102,0,0,0,578]],
[[704],[678,92],[722,136,110],[128,714],[227,813,0,0,237],[0,0,0,0,0,0,691],[0,0,0,0,0,0,0,566],[0,157,0,0,733],[0,48,0,0,624,0,67],[0,0,172,0,214,0,771],[46,0,658,0,0,0,59],[0,99,0,0,0,576]],
[[698],[666,74],[734,142,110],[122,714],[218,810,0,0,234],[0,0,0,0,0,0,682],[0,0,0,0,0,0,0,572],[0,154,0,0,730],[0,42,0,0,618,0,58],[0,0,154,0,202,0,762],[46,0,670,0,0,0,62],[0,90,0,0,0,570]],
[[692],[654,56],[746,148,110],[116,714],[209,807,0,0,231],[0,0,0,0,0,0,673],[0,0,0,0,0,0,0,578],[0,151,0,0,727],[0,36,0,0,612,0,49],[0,0,136,0,190,0,753],[46,0,682,0,0,0,65],[0,81,0,0,0,564]],
[[688],[646,44],[754,152,110],[112,714],[203,805,0,0,229],[0,0,0,0,0,0,667],[0,0,0,0,0,0,0,582],[0,149,0,0,725],[0,32,0,0,608,0,43],[0,0,124,0,182,0,747],[46,0,690,0,0,0,67],[0,75,0,0,0,560]],
[[684],[638,32],[762,156,110],[108,714],[197,803,0,0,227],[0,0,0,0,0,0,661],[0,0,0,0,0,0,0,586],[0,147,0,0,723],[0,28,0,0,604,0,37],[0,0,112,0,174,0,741],[46,0,698,0,0,0,69],[0,69,0,0,0,556]],
[[151],[159],[178,6,14],[0,169],[26,198,0,0,44],[0,0,0,0,0,0,183],[0,0,0,0,0,0,0,171],[0,13,0,0,167],[0,0,0,0,146],[0,0,55,0,39,0,195],[11,0,175,0,0,0,35],[0,66,43,0,0,191]],
[[706],[706,122],[698,114,114],[186,770],[70,654,0,0,134],[0,0,0,0,0,0,707],[0,0,0,0,0,0,0,682],[0,166,0,0,686],[0,258,0,0,778,0,174],[0,0,23,0,2,0,606],[22,0,606,0,0,0,23],[0,0,0,0,0,565]]]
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

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine05
