module
public import DistinctCycleLengths.V2K14FixedAffine10
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine10
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows2Table : List (List (List ℕ)) := [
[[670],[670,50],[670,50,50],[50,670],[50,670,0,0,50],[0,0,0,0,0,0,670],[0,0,0,0,0,0,0,670],[0,50,0,0,670],[0,0,50,0,50,0,0,670],[50,0,0,670,0,0,0,50],[0,50,0,50,0,670],[0,50,0,0,670,0,0,50]],
[[669],[669,48],[669,48,48],[48,669],[48,669,0,0,48],[0,0,0,0,0,0,669],[0,0,0,0,0,0,0,669],[0,48,0,0,669],[0,0,48,0,48,0,0,669],[48,0,0,669,0,0,0,48],[0,48,0,48,0,669],[0,48,0,0,669,0,0,48]],
[[668],[668,46],[668,46,46],[46,668],[46,668,0,0,46],[0,0,0,0,0,0,668],[0,0,0,0,0,0,0,668],[0,46,0,0,668],[0,0,46,0,46,0,0,668],[46,0,0,668,0,0,0,46],[0,46,0,46,0,668],[0,46,0,0,668,0,0,46]],
[[667],[667,44],[667,44,44],[44,667],[44,667,0,0,44],[0,0,0,0,0,0,667],[0,0,0,0,0,0,0,667],[0,44,0,0,667],[0,0,44,0,44,0,0,667],[44,0,0,667,0,0,0,44],[0,44,0,44,0,667],[0,44,0,0,667,0,0,44]],
[[666],[666,42],[666,42,42],[42,666],[42,666,0,0,42],[0,0,0,0,0,0,666],[0,0,0,0,0,0,0,666],[0,42,0,0,666],[0,0,42,0,42,0,0,666],[42,0,0,666,0,0,0,42],[0,42,0,42,0,666],[0,42,0,0,666,0,0,42]],
[[663],[663,36],[663,36,36],[36,663],[36,663,0,0,36],[0,0,0,0,0,0,663],[0,0,0,0,0,0,0,663],[0,36,0,0,663],[0,0,36,0,36,0,0,663],[36,0,0,663,0,0,0,36],[0,36,0,36,0,663],[0,36,0,0,663,0,0,36]],
[[678],[678,66],[678,66,66],[66,678],[66,678,0,0,66],[0,0,0,0,0,0,678],[66,0,678,0,0,0,66],[66,0,0,678],[66,0,0,678,0,0,0,0,66],[0,66,0,0,678],[0,66,0,0,0,678],[0,0,0,66,0,0,0,0,678],[0,66,0,0,0,678,0,0,0,66],[0,66,0,0,678,0,66],[0,0,66,0,66,0,678]],
[[677],[677,64],[677,64,64],[64,677],[64,677,0,0,64],[0,0,0,0,0,0,677],[64,0,677,0,0,0,64],[64,0,0,677],[64,0,0,677,0,0,0,0,64],[0,64,0,0,677],[0,64,0,0,0,677],[0,0,0,64,0,0,0,0,677],[0,64,0,0,0,677,0,0,0,64],[0,64,0,0,677,0,64],[0,0,64,0,64,0,677]]]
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
[[675],[675,60],[675,60,60],[60,675],[60,675,0,0,60],[0,0,0,0,0,0,675],[60,0,675,0,0,0,60],[60,0,0,675],[60,0,0,675,0,0,0,0,60],[0,60,0,0,675],[0,60,0,0,0,675],[0,0,0,60,0,0,0,0,675],[0,60,0,0,0,675,0,0,0,60],[0,60,0,0,675,0,60],[0,0,60,0,60,0,675]],
[[674],[674,58],[674,58,58],[58,674],[58,674,0,0,58],[0,0,0,0,0,0,674],[58,0,674,0,0,0,58],[58,0,0,674],[58,0,0,674,0,0,0,0,58],[0,58,0,0,674],[0,58,0,0,0,674],[0,0,0,58,0,0,0,0,674],[0,58,0,0,0,674,0,0,0,58],[0,58,0,0,674,0,58],[0,0,58,0,58,0,674]],
[[671],[671,52],[671,52,52],[52,671],[52,671,0,0,52],[0,0,0,0,0,0,671],[52,0,671,0,0,0,52],[52,0,0,671],[52,0,0,671,0,0,0,0,52],[0,52,0,0,671],[0,52,0,0,0,671],[0,0,0,52,0,0,0,0,671],[0,52,0,0,0,671,0,0,0,52],[0,52,0,0,671,0,52],[0,0,52,0,52,0,671]],
[[669],[669,48],[669,48,48],[48,669],[48,669,0,0,48],[0,0,0,0,0,0,669],[48,0,669,0,0,0,48],[48,0,0,669],[48,0,0,669,0,0,0,0,48],[0,48,0,0,669],[0,48,0,0,0,669],[0,0,0,48,0,0,0,0,669],[0,48,0,0,0,669,0,0,0,48],[0,48,0,0,669,0,48],[0,0,48,0,48,0,669]],
[[682],[682,74],[682,74,74],[74,682],[74,682,0,0,74],[0,0,0,0,0,0,682],[74,0,682,0,0,0,74],[74,0,0,682],[74,0,0,682,0,0,0,0,74],[0,74,0,0,682],[0,74,0,0,0,682],[0,0,0,74,0,0,0,0,682],[0,74,0,0,0,682,0,0,0,74],[0,74,0,0,682,0,74],[0,0,74,0,74,0,682]],
[[680],[680,70],[680,70,70],[70,680],[70,680,0,0,70],[0,0,0,0,0,0,680],[70,0,680,0,0,0,70],[70,0,0,680],[70,0,0,680,0,0,0,0,70],[0,70,0,0,680],[0,70,0,0,0,680],[0,0,0,70,0,0,0,0,680],[0,70,0,0,0,680,0,0,0,70],[0,70,0,0,680,0,70],[0,0,70,0,70,0,680]],
[[679],[679,68],[679,68,68],[68,679],[68,679,0,0,68],[0,0,0,0,0,0,679],[68,0,679,0,0,0,68],[68,0,0,679],[68,0,0,679,0,0,0,0,68],[0,68,0,0,679],[0,68,0,0,0,679],[0,0,0,68,0,0,0,0,679],[0,68,0,0,0,679,0,0,0,68],[0,68,0,0,679,0,68],[0,0,68,0,68,0,679]],
[[694],[694,98],[694,98,98],[0,0,0,0,694],[0,0,0,0,0,694],[0,0,0,0,0,0,694],[0,0,0,0,0,0,0,694],[0,0,0,0,0,0,0,0,694],[0,0,0,0,0,0,0,0,0,694],[0,98,0,0,694],[0,98,0,0,694,0,0,0,0,0,98],[0,98,0,0,0,694],[0,98,0,0,0,694,0,0,0,0,0,0,98],[0,0,0,98,0,0,0,0,694],[0,0,98,0,0,0,694],[0,0,0,98,0,0,0,0,694,0,98],[0,0,98,0,0,0,0,694],[0,0,98,0,0,0,694,0,0,0,98],[0,0,0,98,0,0,0,0,0,694],[0,0,98,0,0,0,0,694,0,0,0,0,98],[0,0,0,98,0,0,0,0,0,694,0,0,0,98]]]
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

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine10
