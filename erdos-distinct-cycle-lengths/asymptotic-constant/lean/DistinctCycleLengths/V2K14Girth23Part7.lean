module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.V2K14MovingAffine23
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def part14Table : List (List (List ℕ)) := [
[[304],[304],[0,0,0,528],[36,377],[0,0,0,0,0,377],[200,0,0,317],[469,128,128,586,0,0,258],[0,0,0,0,0,0,0,0,400],[24,365,0,0,97],[0,0,109,0,0,377],[0,0,85,0,0,353,85],[0,0,0,0,108,0,0,0,353],[0,0,0,0,132,0,85,0,377]],
[[499],[0,0,513],[0,0,0,304],[0,0,0,0,304],[442,296,574],[0,48,0,389],[0,12,26,353,0,97],[185,39,317,0,0,246]],
[[306],[377,38],[354,15,86],[0,0,0,0,376],[0,0,0,0,0,378],[0,306,0,0,37],[0,326,0,0,595],[0,328,0,280,597,547]],
[[401],[354,110],[0,0,0,329],[0,0,0,0,342],[0,0,0,0,0,378],[327,83,36,643],[0,74,0,0,377],[0,39,0,0,0,306],[181,0,0,497,0,0,499],[0,99,0,0,402,0,0,134],[0,0,0,0,96,0,0,364],[0,0,0,0,38,25,0,306],[10,0,0,326,0,0,324,0,178]],
[[390],[338,83],[0,0,0,302],[115,370],[0,0,0,0,0,490],[73,328,0,0,53],[189,0,0,532],[238,0,313,581,0,468]],
[[383],[0,0,597],[0,0,0,373],[78,340,30,68],[282,20,330],[0,115,0,387],[0,0,6,0,0,321],[0,0,9,0,0,324],[0,0,0,101,0,38,359],[273,11,321,0,0,6]],
[[515],[0,0,643],[176,306,174],[176,306,174],[319,189,321],[333,203,335,0,0,11],[0,38,0,377],[0,38,0,0,377],[0,42,0,381,0,0,0,113],[0,0,0,93,0,0,0,361],[0,0,0,109,0,0,0,377,93],[0,0,0,0,109,0,0,93,377],[35,0,37,0,0,361,0,0,93]],
[[306],[306],[0,0,0,384],[0,0,0,0,377],[0,0,0,0,0,377],[42,381,0,0,113],[337,0,0,598],[337,283,19,598,551]]]
private theorem part14Entry0 : checks part14[0] part14Table[0] := by decide +kernel
private theorem part14Entry1 : checks part14[1] part14Table[1] := by decide +kernel
private theorem part14Entry2 : checks part14[2] part14Table[2] := by decide +kernel
private theorem part14Entry3 : checks part14[3] part14Table[3] := by decide +kernel
private theorem part14Entry4 : checks part14[4] part14Table[4] := by decide +kernel
private theorem part14Entry5 : checks part14[5] part14Table[5] := by decide +kernel
private theorem part14Entry6 : checks part14[6] part14Table[6] := by decide +kernel
private theorem part14Entry7 : checks part14[7] part14Table[7] := by decide +kernel
private theorem part14ValidGirth : checkList part14 part14Table := by
  change (checks part14[0] part14Table[0] && (checks part14[1] part14Table[1] && (checks part14[2] part14Table[2] && (checks part14[3] part14Table[3] && (checks part14[4] part14Table[4] && (checks part14[5] part14Table[5] && (checks part14[6] part14Table[6] && (checks part14[7] part14Table[7] && true)))))))) = true
  simp only [part14Entry0,part14Entry1,part14Entry2,part14Entry3,part14Entry4,part14Entry5,part14Entry6,part14Entry7,Bool.and_self]
theorem part14Girth : ∀ r ∈ part14, ∃ t, checks r t := checkList_sound part14ValidGirth

private def part15Table : List (List (List ℕ)) := [
[[503],[304,162],[306,164],[0,0,0,0,515],[0,0,0,0,0,385],[0,0,0,0,0,0,377],[20,0,361,0,0,101],[309,451,0,0,581],[309,451,257,0,581,517]],
[[311],[306],[0,0,0,525],[48,382],[46,0,385],[195,0,0,315],[193,0,0,313],[27,361,0,0,98],[0,87,0,0,350],[0,134,0,0,397,102],[0,0,122,0,87,382],[0,0,0,31,0,98,361]],
[[507],[0,0,499],[0,0,0,301],[144,282],[176,38,322],[184,46,330,0,0,7],[0,21,0,365],[0,35,0,379,0,99],[0,0,40,83,0,363],[0,0,55,0,0,88,370]],
[[322],[315],[0,0,0,383],[47,370],[0,0,0,0,0,358],[57,380,0,0,105],[349,26,19,611],[325,2,266,587,0,553]],
[[374],[302,31],[370,99,27],[99,370],[0,0,0,0,0,379],[31,302,0,0,27],[0,0,318,0,0,584],[336,584,266,61,584]],
[[510],[302,167],[302,167],[0,0,0,0,466],[27,0,370],[27,0,0,370],[31,0,374,0,0,99],[0,0,87,0,0,362],[0,134,0,0,313],[0,134,0,0,313]],
[[374],[302,31],[370,99,27],[99,370],[0,0,0,0,0,379],[31,302,0,0,27],[0,0,317,0,0,583],[337,583,266,62,583]],
[[510],[302,167],[302,167],[0,0,0,0,465],[27,0,370],[27,0,0,370],[31,0,374,0,0,99],[0,0,87,0,0,362],[0,133,0,0,313],[0,133,0,0,313]]]
private theorem part15Entry0 : checks part15[0] part15Table[0] := by decide +kernel
private theorem part15Entry1 : checks part15[1] part15Table[1] := by decide +kernel
private theorem part15Entry2 : checks part15[2] part15Table[2] := by decide +kernel
private theorem part15Entry3 : checks part15[3] part15Table[3] := by decide +kernel
private theorem part15Entry4 : checks part15[4] part15Table[4] := by decide +kernel
private theorem part15Entry5 : checks part15[5] part15Table[5] := by decide +kernel
private theorem part15Entry6 : checks part15[6] part15Table[6] := by decide +kernel
private theorem part15Entry7 : checks part15[7] part15Table[7] := by decide +kernel
private theorem part15ValidGirth : checkList part15 part15Table := by
  change (checks part15[0] part15Table[0] && (checks part15[1] part15Table[1] && (checks part15[2] part15Table[2] && (checks part15[3] part15Table[3] && (checks part15[4] part15Table[4] && (checks part15[5] part15Table[5] && (checks part15[6] part15Table[6] && (checks part15[7] part15Table[7] && true)))))))) = true
  simp only [part15Entry0,part15Entry1,part15Entry2,part15Entry3,part15Entry4,part15Entry5,part15Entry6,part15Entry7,Bool.and_self]
theorem part15Girth : ∀ r ∈ part15, ∃ t, checks r t := checkList_sound part15ValidGirth

end DistinctCycleLengths.V2K14Moving.V2K14MovingAffine23
