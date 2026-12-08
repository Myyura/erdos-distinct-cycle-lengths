module
public import DistinctCycleLengths.V2K14FixedGirth08Part0
public import DistinctCycleLengths.V2K14FixedGirth08Part1
public import DistinctCycleLengths.V2K14FixedGirth08Part2
public import DistinctCycleLengths.V2K14FixedGirth08Part3

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine08
open V2K14.Girth V2K14Fixed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem girth : ∀ r ∈ rows, ∃ t, checks r t := by
  simp only [rows,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨rows0Girth,rows1Girth⟩,rows2Girth⟩,rows3Girth⟩,rows4Girth⟩,rows5Girth⟩,rows6Girth⟩,rows7Girth⟩

end DistinctCycleLengths.V2K14Fixed.V2K14FixedAffine08
