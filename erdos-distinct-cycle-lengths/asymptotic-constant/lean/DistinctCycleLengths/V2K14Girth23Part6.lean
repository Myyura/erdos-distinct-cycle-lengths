module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.V2K14MovingAffine23
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def part12Table : List (List (List ℕ)) := [
[[503],[325,183],[325,183,5],[0,0,0,0,643],[0,0,0,0,0,377],[0,0,0,0,0,0,377],[179,321,0,0,323],[188,330,0,0,332,0,0,10],[0,37,0,0,39,0,0,361],[0,53,0,0,55,0,0,377,93],[0,62,0,0,64,0,0,93,377],[0,0,89,0,0,357,0,89],[41,0,361,0,0,93]],
[[318],[318],[0,0,0,371],[50,377],[50,0,377],[34,361,0,0,93],[324,0,0,598],[324,283,0,598,551]],
[[503],[325,183],[325,183,5],[0,0,0,0,643],[0,0,0,0,0,377],[0,0,0,0,0,0,377],[176,318,0,0,320],[185,327,0,0,329,0,0,4],[0,34,0,0,36,0,0,361],[0,50,0,0,52,0,0,377,93],[0,59,0,0,61,0,0,93,377],[0,0,89,0,0,357,0,89],[41,0,361,0,0,93]],
[[318],[318],[0,0,0,368],[50,377],[50,0,377],[34,361,0,0,93],[318,0,0,595],[318,277,0,595,545]],
[[507],[300,162],[300,162],[0,0,0,0,514],[0,0,333],[0,0,0,343],[71,0,416,0,0,104],[0,0,57,0,0,369],[46,184,0,0,315],[36,174,0,0,305]],
[[334],[369,58],[369,58,93],[0,0,0,0,362],[93,0,369],[13,324,0,0,41],[0,299,0,0,582],[250,306,0,526,589]],
[[374],[321,50],[355,84,31],[106,377],[0,0,0,0,0,467],[0,0,0,0,0,0,331],[67,338,0,0,70],[0,94,0,0,362],[0,0,0,185,0,0,499],[0,0,0,0,0,150,296]],
[[319],[346,20],[0,0,0,358],[29,355],[78,0,377],[48,374,0,0,84],[330,4,31,617],[273,242,0,560,532]]]
private theorem part12Entry0 : checks part12[0] part12Table[0] := by decide +kernel
private theorem part12Entry1 : checks part12[1] part12Table[1] := by decide +kernel
private theorem part12Entry2 : checks part12[2] part12Table[2] := by decide +kernel
private theorem part12Entry3 : checks part12[3] part12Table[3] := by decide +kernel
private theorem part12Entry4 : checks part12[4] part12Table[4] := by decide +kernel
private theorem part12Entry5 : checks part12[5] part12Table[5] := by decide +kernel
private theorem part12Entry6 : checks part12[6] part12Table[6] := by decide +kernel
private theorem part12Entry7 : checks part12[7] part12Table[7] := by decide +kernel
private theorem part12ValidGirth : checkList part12 part12Table := by
  change (checks part12[0] part12Table[0] && (checks part12[1] part12Table[1] && (checks part12[2] part12Table[2] && (checks part12[3] part12Table[3] && (checks part12[4] part12Table[4] && (checks part12[5] part12Table[5] && (checks part12[6] part12Table[6] && (checks part12[7] part12Table[7] && true)))))))) = true
  simp only [part12Entry0,part12Entry1,part12Entry2,part12Entry3,part12Entry4,part12Entry5,part12Entry6,part12Entry7,Bool.and_self]
theorem part12Girth : ∀ r ∈ part12, ∃ t, checks r t := checkList_sound part12ValidGirth

private def part13Table : List (List (List ℕ)) := [
[[304],[499,158],[0,0,0,304],[0,0,0,0,328],[36,0,0,377],[12,0,0,353,0,85],[0,280,0,0,597],[0,207,0,208,524,476]],
[[377],[353,85],[304,36,12],[0,0,0,0,377],[0,0,0,0,0,353],[0,0,0,0,0,0,539],[0,85,0,0,353],[0,109,0,0,377,0,0,85],[0,0,0,304,0,0,198],[0,85,0,0,0,377],[0,85,0,0,0,377,0,109],[0,0,0,222,0,0,328],[150,0,150,491,0,12,597,280]],
[[362],[0,0,607],[84,367,46],[15,298,0,20],[565,282,603,4],[0,89,0,367],[0,20,0,298,0,20],[355,72,393,73,0,351]],
[[367],[367,89],[0,0,0,331],[89,367],[0,0,0,0,0,284],[184,0,0,498],[0,0,145,0,0,506],[0,0,0,12,0,298,159],[99,0,377,0,0,16],[3,0,0,317,0,31,170]],
[[403],[331,89],[371,129,57],[105,347],[0,0,0,0,0,344],[0,0,0,0,0,0,371],[79,321,0,0,23],[83,0,0,357],[0,0,312,0,0,613],[0,0,19,0,14,320,288]],
[[491],[329,175],[327,173,11],[0,0,0,0,542],[61,0,377],[58,0,374,0,0,106],[71,225,0,0,328],[336,490,20,276,593]],
[[307],[375,37],[355,17,85],[0,0,0,0,535],[0,0,0,0,0,355],[0,0,0,0,0,0,379],[0,217,0,0,327],[0,0,86,0,0,376],[0,0,89,0,0,379,0,110],[0,307,0,0,197],[0,0,89,0,0,0,355],[0,217,0,0,327,0,0,9]],
[[499],[0,0,520],[161,307,36],[0,0,0,0,307],[470,324,595],[470,324,595,0,0,545],[204,58,329,0,0,379,279],[0,14,0,0,352],[0,41,0,86,379]]]
private theorem part13Entry0 : checks part13[0] part13Table[0] := by decide +kernel
private theorem part13Entry1 : checks part13[1] part13Table[1] := by decide +kernel
private theorem part13Entry2 : checks part13[2] part13Table[2] := by decide +kernel
private theorem part13Entry3 : checks part13[3] part13Table[3] := by decide +kernel
private theorem part13Entry4 : checks part13[4] part13Table[4] := by decide +kernel
private theorem part13Entry5 : checks part13[5] part13Table[5] := by decide +kernel
private theorem part13Entry6 : checks part13[6] part13Table[6] := by decide +kernel
private theorem part13Entry7 : checks part13[7] part13Table[7] := by decide +kernel
private theorem part13ValidGirth : checkList part13 part13Table := by
  change (checks part13[0] part13Table[0] && (checks part13[1] part13Table[1] && (checks part13[2] part13Table[2] && (checks part13[3] part13Table[3] && (checks part13[4] part13Table[4] && (checks part13[5] part13Table[5] && (checks part13[6] part13Table[6] && (checks part13[7] part13Table[7] && true)))))))) = true
  simp only [part13Entry0,part13Entry1,part13Entry2,part13Entry3,part13Entry4,part13Entry5,part13Entry6,part13Entry7,Bool.and_self]
theorem part13Girth : ∀ r ∈ part13, ∃ t, checks r t := checkList_sound part13ValidGirth

end DistinctCycleLengths.V2K14Moving.V2K14MovingAffine23
