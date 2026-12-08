module
public import DistinctCycleLengths.V2K14Girth24Part0
public import DistinctCycleLengths.V2K14Girth24Part1
public import DistinctCycleLengths.V2K14Girth24Part2

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.V2K14MovingAffine24
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem girth : ∀ r ∈ rows, ∃ t, checks r t := by
  simp only [rows,List.forall_mem_append]
  exact ⟨⟨⟨⟨part0Girth,part1Girth⟩,part2Girth⟩,part3Girth⟩,part4Girth⟩

end DistinctCycleLengths.V2K14Moving.V2K14MovingAffine24
