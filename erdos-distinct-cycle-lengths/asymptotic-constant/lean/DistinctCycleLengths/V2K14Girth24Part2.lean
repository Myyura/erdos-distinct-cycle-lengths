module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2K14GirthBounds

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.V2K14MovingAffine24
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def part4Table : List (List (List ℕ)) := [
[[427],[301,83],[281,63],[63,281],[63,281],[0,0,0,0,0,0,313],[0,0,0,281],[107,0,451],[0,0,269,0,75],[0,0,95,0,289],[0,0,0,0,0,0,313],[0,0,0,0,0,0,313],[0,0,0,0,0,281]],
[[296],[296],[0,0,0,433],[0,0,0,0,273],[0,0,0,0,0,356],[7,356,0,0,0,67],[7,0,356],[7,0,356,0,0,0,0,67],[73,0,0,285],[69,0,0,281],[0,0,0,0,281],[0,0,0,0,0,0,0,0,0,0,0,0,356],[0,0,0,0,0,0,0,0,0,0,0,0,0,356],[0,0,0,0,0,0,0,0,0,0,0,356],[0,0,0,0,0,0,0,0,0,0,0,356,67],[0,0,0,0,0,67,0,0,0,0,0,67,356],[0,67,0,0,0,356,0,0,0,0,0,0,67],[0,0,0,0,0,0,67,0,0,0,0,67,0,356],[0,0,67,0,0,0,0,356,0,0,0,0,67],[61,0,0,0,433,0,0,0,0,0,0,69],[0,0,0,0,73,0,0,0,0,285],[0,0,0,79,0,0,0,0,0,83,443]]]
private theorem part4Entry0 : checks part4[0] part4Table[0] := by decide +kernel
private theorem part4Entry1 : checks part4[1] part4Table[1] := by decide +kernel
private theorem part4ValidGirth : checkList part4 part4Table := by
  change (checks part4[0] part4Table[0] && (checks part4[1] part4Table[1] && true)) = true
  simp only [part4Entry0,part4Entry1,Bool.and_self]
theorem part4Girth : ∀ r ∈ part4, ∃ t, checks r t := checkList_sound part4ValidGirth

end DistinctCycleLengths.V2K14Moving.V2K14MovingAffine24
