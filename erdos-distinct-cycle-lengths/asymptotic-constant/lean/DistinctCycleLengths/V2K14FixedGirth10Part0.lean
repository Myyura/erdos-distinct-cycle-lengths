module
public import DistinctCycleLengths.V2K14FixedAffine10
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine10
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def rows0Table : List (List (List ℕ)) := [
[[724],[724,158],[724,158,158],[158,724],[158,724,0,0,158],[158,0,724],[0,158,0,0,724],[0,158,0,0,724,0,0,158],[158,0,0,724],[158,0,0,724,0,158],[0,158,0,158,0,724],[0,0,0,0,158,158,0,724]],
[[723],[723,156],[723,156,156],[156,723],[156,723,0,0,156],[156,0,723],[0,156,0,0,723],[0,156,0,0,723,0,0,156],[156,0,0,723],[156,0,0,723,0,156],[0,156,0,156,0,723],[0,0,0,0,156,156,0,723]],
[[722],[722,154],[722,154,154],[154,722],[154,722,0,0,154],[154,0,722],[0,154,0,0,722],[0,154,0,0,722,0,0,154],[154,0,0,722],[154,0,0,722,0,154],[0,154,0,154,0,722],[0,0,0,0,154,154,0,722]],
[[720],[720,150],[720,150,150],[150,720],[150,720,0,0,150],[150,0,720],[0,150,0,0,720],[0,150,0,0,720,0,0,150],[150,0,0,720],[150,0,0,720,0,150],[0,150,0,150,0,720],[0,0,0,0,150,150,0,720]],
[[719],[719,148],[719,148,148],[148,719],[148,719,0,0,148],[148,0,719],[0,148,0,0,719],[0,148,0,0,719,0,0,148],[148,0,0,719],[148,0,0,719,0,148],[0,148,0,148,0,719],[0,0,0,0,148,148,0,719]],
[[706],[706,122],[706,122,122],[122,706],[122,706,0,0,122],[122,0,706],[0,122,0,0,706],[0,122,0,0,706,0,0,122],[122,0,0,706],[122,0,0,706,0,122],[0,122,0,122,0,706],[0,0,0,0,122,122,0,706]],
[[705],[705,120],[705,120,120],[120,705],[120,705,0,0,120],[120,0,705],[0,120,0,0,705],[0,120,0,0,705,0,0,120],[120,0,0,705],[120,0,0,705,0,120],[0,120,0,120,0,705],[0,0,0,0,120,120,0,705]],
[[702],[702,114],[702,114,114],[114,702],[114,702,0,0,114],[114,0,702],[0,114,0,0,702],[0,114,0,0,702,0,0,114],[114,0,0,702],[114,0,0,702,0,114],[0,114,0,114,0,702],[0,0,0,0,114,114,0,702]]]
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
[[701],[701,112],[701,112,112],[112,701],[112,701,0,0,112],[112,0,701],[0,112,0,0,701],[0,112,0,0,701,0,0,112],[112,0,0,701],[112,0,0,701,0,112],[0,112,0,112,0,701],[0,0,0,0,112,112,0,701]],
[[700],[700,110],[700,110,110],[110,700],[110,700,0,0,110],[110,0,700],[0,110,0,0,700],[0,110,0,0,700,0,0,110],[110,0,0,700],[110,0,0,700,0,110],[0,110,0,110,0,700],[0,0,0,0,110,110,0,700]],
[[678],[678,66],[678,66,66],[66,678],[66,678,0,0,66],[0,0,0,0,0,0,678],[0,0,0,0,0,0,0,678],[0,66,0,0,678],[0,0,66,0,66,0,0,678],[66,0,0,678,0,0,0,66],[0,66,0,66,0,678],[0,66,0,0,678,0,0,66]],
[[676],[676,62],[676,62,62],[62,676],[62,676,0,0,62],[0,0,0,0,0,0,676],[0,0,0,0,0,0,0,676],[0,62,0,0,676],[0,0,62,0,62,0,0,676],[62,0,0,676,0,0,0,62],[0,62,0,62,0,676],[0,62,0,0,676,0,0,62]],
[[675],[675,60],[675,60,60],[60,675],[60,675,0,0,60],[0,0,0,0,0,0,675],[0,0,0,0,0,0,0,675],[0,60,0,0,675],[0,0,60,0,60,0,0,675],[60,0,0,675,0,0,0,60],[0,60,0,60,0,675],[0,60,0,0,675,0,0,60]],
[[674],[674,58],[674,58,58],[58,674],[58,674,0,0,58],[0,0,0,0,0,0,674],[0,0,0,0,0,0,0,674],[0,58,0,0,674],[0,0,58,0,58,0,0,674],[58,0,0,674,0,0,0,58],[0,58,0,58,0,674],[0,58,0,0,674,0,0,58]],
[[673],[673,56],[673,56,56],[56,673],[56,673,0,0,56],[0,0,0,0,0,0,673],[0,0,0,0,0,0,0,673],[0,56,0,0,673],[0,0,56,0,56,0,0,673],[56,0,0,673,0,0,0,56],[0,56,0,56,0,673],[0,56,0,0,673,0,0,56]],
[[671],[671,52],[671,52,52],[52,671],[52,671,0,0,52],[0,0,0,0,0,0,671],[0,0,0,0,0,0,0,671],[0,52,0,0,671],[0,0,52,0,52,0,0,671],[52,0,0,671,0,0,0,52],[0,52,0,52,0,671],[0,52,0,0,671,0,0,52]]]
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

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine10
