module
public import DistinctCycleLengths.V2K14FixedAffine09
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine09
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows6Table : List (List (List ℕ)) := [
[[717],[717,144],[717,144,144],[144,717],[144,717,0,0,144],[144,0,717],[0,144,0,0,717],[0,144,0,0,717,0,0,144],[144,0,0,717],[144,0,0,717,0,144],[0,144,0,144,0,717],[0,0,0,0,144,144,0,717]],
[[716],[716,142],[716,142,142],[142,716],[142,716,0,0,142],[142,0,716],[0,142,0,0,716],[0,142,0,0,716,0,0,142],[142,0,0,716],[142,0,0,716,0,142],[0,142,0,142,0,716],[0,0,0,0,142,142,0,716]],
[[715],[715,140],[715,140,140],[140,715],[140,715,0,0,140],[140,0,715],[0,140,0,0,715],[0,140,0,0,715,0,0,140],[140,0,0,715],[140,0,0,715,0,140],[0,140,0,140,0,715],[0,0,0,0,140,140,0,715]],
[[714],[714,138],[714,138,138],[138,714],[138,714,0,0,138],[138,0,714],[0,138,0,0,714],[0,138,0,0,714,0,0,138],[138,0,0,714],[138,0,0,714,0,138],[0,138,0,138,0,714],[0,0,0,0,138,138,0,714]],
[[713],[713,136],[713,136,136],[136,713],[136,713,0,0,136],[136,0,713],[0,136,0,0,713],[0,136,0,0,713,0,0,136],[136,0,0,713],[136,0,0,713,0,136],[0,136,0,136,0,713],[0,0,0,0,136,136,0,713]],
[[712],[712,134],[712,134,134],[134,712],[134,712,0,0,134],[134,0,712],[0,134,0,0,712],[0,134,0,0,712,0,0,134],[134,0,0,712],[134,0,0,712,0,134],[0,134,0,134,0,712],[0,0,0,0,134,134,0,712]],
[[708],[708,126],[708,126,126],[126,708],[126,708,0,0,126],[126,0,708],[0,126,0,0,708],[0,126,0,0,708,0,0,126],[126,0,0,708],[126,0,0,708,0,126],[0,126,0,126,0,708],[0,0,0,0,126,126,0,708]],
[[736],[736,182],[736,182,182],[182,736],[182,736,0,0,182],[182,0,736],[0,182,0,0,736],[0,182,0,0,736,0,0,182],[182,0,0,736],[182,0,0,736,0,182],[0,182,0,182,0,736],[0,0,0,0,182,182,0,736]]]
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
[[735],[735,180],[735,180,180],[180,735],[180,735,0,0,180],[180,0,735],[0,180,0,0,735],[0,180,0,0,735,0,0,180],[180,0,0,735],[180,0,0,735,0,180],[0,180,0,180,0,735],[0,0,0,0,180,180,0,735]],
[[733],[733,176],[733,176,176],[176,733],[176,733,0,0,176],[176,0,733],[0,176,0,0,733],[0,176,0,0,733,0,0,176],[176,0,0,733],[176,0,0,733,0,176],[0,176,0,176,0,733],[0,0,0,0,176,176,0,733]],
[[732],[732,174],[732,174,174],[174,732],[174,732,0,0,174],[174,0,732],[0,174,0,0,732],[0,174,0,0,732,0,0,174],[174,0,0,732],[174,0,0,732,0,174],[0,174,0,174,0,732],[0,0,0,0,174,174,0,732]],
[[730],[730,170],[730,170,170],[170,730],[170,730,0,0,170],[170,0,730],[0,170,0,0,730],[0,170,0,0,730,0,0,170],[170,0,0,730],[170,0,0,730,0,170],[0,170,0,170,0,730],[0,0,0,0,170,170,0,730]],
[[729],[729,168],[729,168,168],[168,729],[168,729,0,0,168],[168,0,729],[0,168,0,0,729],[0,168,0,0,729,0,0,168],[168,0,0,729],[168,0,0,729,0,168],[0,168,0,168,0,729],[0,0,0,0,168,168,0,729]],
[[728],[728,166],[728,166,166],[166,728],[166,728,0,0,166],[166,0,728],[0,166,0,0,728],[0,166,0,0,728,0,0,166],[166,0,0,728],[166,0,0,728,0,166],[0,166,0,166,0,728],[0,0,0,0,166,166,0,728]],
[[726],[726,162],[726,162,162],[162,726],[162,726,0,0,162],[162,0,726],[0,162,0,0,726],[0,162,0,0,726,0,0,162],[162,0,0,726],[162,0,0,726,0,162],[0,162,0,162,0,726],[0,0,0,0,162,162,0,726]],
[[725],[725,160],[725,160,160],[160,725],[160,725,0,0,160],[160,0,725],[0,160,0,0,725],[0,160,0,0,725,0,0,160],[160,0,0,725],[160,0,0,725,0,160],[0,160,0,160,0,725],[0,0,0,0,160,160,0,725]]]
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

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine09
