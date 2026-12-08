module
public import DistinctCycleLengths.V2K14Girth22Part0
public import DistinctCycleLengths.V2K14Girth22Part1
public import DistinctCycleLengths.V2K14Girth22Part2
public import DistinctCycleLengths.V2K14Girth22Part3
public import DistinctCycleLengths.V2K14Girth22Part4
public import DistinctCycleLengths.V2K14Girth22Part5
public import DistinctCycleLengths.V2K14Girth22Part6
public import DistinctCycleLengths.V2K14Girth22Part7

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.V2K14MovingAffine22
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem girth : ∀ r ∈ rows, ∃ t, checks r t := by
  simp only [rows,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨part0Girth,part1Girth⟩,part2Girth⟩,part3Girth⟩,part4Girth⟩,part5Girth⟩,part6Girth⟩,part7Girth⟩,part8Girth⟩,part9Girth⟩,part10Girth⟩,part11Girth⟩,part12Girth⟩,part13Girth⟩,part14Girth⟩,part15Girth⟩

end DistinctCycleLengths.V2K14Moving.V2K14MovingAffine22
