module
public import DistinctCycleLengths.V2K14FixedAffine05
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine05
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows6Table : List (List (List ℕ)) := [
[[666],[634,10],[678,54,22],[73,697],[0,586],[0,0,0,0,0,0,662],[0,0,0,0,0,0,0,591],[0,3,0,0,596],[0,173,0,0,766,0,72],[0,0,118,0,52,0,746],[169,0,825,0,0,0,197],[0,46,285,0,0,750]],
[[612],[670],[660,0,40],[8,686],[113,791,0,0,187],[0,0,0,0,0,0,810],[0,0,0,0,0,0,0,673],[0,0,0,0,602],[0,27,0,0,631],[0,0,292,0,84,0,772],[114,0,734,0,0,0,254],[0,95,38,0,0,594]],
[[608],[672],[656,0,38],[0,678],[107,789,0,0,177],[0,0,0,0,0,0,814],[0,0,0,0,0,0,0,667],[0,0,0,0,610],[0,17,0,0,629],[0,0,292,0,88,0,768],[108,0,726,0,0,0,250],[0,97,34,0,0,598]],
[[686],[694,90],[703,99,107],[114,718],[70,674,0,0,102],[0,0,0,0,0,0,594],[0,0,0,0,0,0,0,602],[0,110,0,0,682],[0,86,0,0,658,0,50],[0,0,66,0,154,0,762],[69,0,665],[0,20,11,0,0,636]],
[[642],[754,106],[595,0,59],[26,674],[82,730,0,0,114],[0,0,0,0,0,0,602],[0,0,0,0,0,0,0,602],[0,18,0,0,634],[0,146,0,0,762,0,106],[0,0,90,0,122,0,778],[93,0,629],[0,92,0,0,0,652]],
[[639],[753,102],[596,0,59],[20,671],[77,728,0,0,109],[0,0,0,0,0,0,600],[0,0,0,0,0,0,0,602],[0,15,0,0,634],[0,141,0,0,760,0,104],[0,0,88,0,122,0,778],[95,0,632],[0,92,0,0,0,654]],
[[633],[751,94],[598,0,59],[8,665],[67,724,0,0,99],[0,0,0,0,0,0,596],[0,0,0,0,0,0,0,602],[0,9,0,0,634],[0,131,0,0,756,0,100],[0,0,84,0,122,0,778],[99,0,638],[0,92,6,0,0,658]],
[[618],[746,74],[603,0,59],[0,650],[42,714,0,0,74],[0,0,0,0,0,0,586],[0,0,0,0,0,0,0,602],[0,0,0,0,634],[0,106,0,0,746,0,90],[0,0,74,0,122,0,778],[109,0,653],[0,92,31,0,0,668]]]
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
[[606],[742,58],[607,0,59],[0,638],[22,706,0,0,54],[0,0,0,0,0,0,578],[0,0,0,0,0,0,0,602],[0,0,0,0,634],[0,86,0,0,738,0,82],[0,0,66,0,122,0,778],[117,0,665],[0,92,51,0,0,676]],
[[600],[740,50],[609,0,59],[0,632],[12,702,0,0,44],[0,0,0,0,0,0,574],[0,0,0,0,0,0,0,602],[0,0,0,0,634],[0,76,0,0,734,0,78],[0,0,62,0,122,0,778],[121,0,671],[0,92,61,0,0,680]],
[[678],[709,97],[662,50,81],[126,738],[0,608,0,0,56],[0,0,0,0,0,0,680],[0,0,0,0,0,0,0,652],[0,30,0,0,582],[0,184,0,0,736,0,28],[0,0,116,0,18,0,726],[205,0,786,0,0,0,176],[0,0,168,0,0,672]],
[[697],[671,78],[662,69,43],[56,649],[131,724,0,0,83],[0,0,0,0,0,0,708],[0,0,0,0,0,0,0,602],[0,25,0,0,666],[0,19,0,0,660,0,36],[0,0,196,0,154,0,778],[147,0,766,0,0,0,184],[0,156,198,0,0,722]],
[[730],[778,218],[618,58,106],[234,794],[53,613,0,0,117],[0,0,0,0,0,0,638],[0,0,0,0,0,0,0,675],[0,158,0,0,654],[0,179,0,0,675,0,39],[0,0,16,0,32,0,668],[130,0,642],[0,0,22,0,0,670]],
[[682],[706,98],[828,220,244],[37,645],[99,707,0,0,62],[0,0,0,0,0,0,531],[0,0,0,0,0,0,0,698],[0,0,0,0,643],[0,85,0,0,730,0,83],[0,0,0,0,99,0,746],[98,0,682],[0,76,51,0,0,659]],
[[682],[700,92],[832,224,242],[43,651],[101,709,0,0,70],[0,0,0,0,0,0,533],[0,0,0,0,0,0,0,694],[0,6,0,0,645],[0,83,0,0,722,0,77],[0,0,0,0,97,0,742],[84,0,674],[0,80,45,0,0,661]],
[[682],[694,86],[836,228,240],[49,657],[103,711,0,0,78],[0,0,0,0,0,0,535],[0,0,0,0,0,0,0,690],[0,14,0,0,647],[0,81,0,0,714,0,71],[0,0,0,0,95,0,738],[70,0,666],[0,84,39,0,0,663]]]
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

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine05
