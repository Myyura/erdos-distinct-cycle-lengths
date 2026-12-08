module
public import DistinctCycleLengths.V2K14FixedAffine
public import DistinctCycleLengths.V2K14FixedGirth00
public import DistinctCycleLengths.V2K14FixedGirth01
public import DistinctCycleLengths.V2K14FixedGirth02
public import DistinctCycleLengths.V2K14FixedGirth03
public import DistinctCycleLengths.V2K14FixedGirth04
public import DistinctCycleLengths.V2K14FixedGirth05
public import DistinctCycleLengths.V2K14FixedGirth06
public import DistinctCycleLengths.V2K14FixedGirth07
public import DistinctCycleLengths.V2K14FixedGirth08
public import DistinctCycleLengths.V2K14FixedGirth09
public import DistinctCycleLengths.V2K14FixedGirth10
public import DistinctCycleLengths.V2K14FixedGirth11
public import DistinctCycleLengths.V2K14FixedGirth12
public import DistinctCycleLengths.V2K14FixedGirth13

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open V2K14.Girth MetricFamily MeasureTheory Finset Set

theorem affine_girth : ∀ r ∈ affineRows, ∃ t, checks r t := by
  simp only [affineRows,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨V2K14FixedAffine00.girth,V2K14FixedAffine01.girth⟩,V2K14FixedAffine02.girth⟩,V2K14FixedAffine03.girth⟩,V2K14FixedAffine04.girth⟩,V2K14FixedAffine05.girth⟩,V2K14FixedAffine06.girth⟩,V2K14FixedAffine07.girth⟩,V2K14FixedAffine08.girth⟩,V2K14FixedAffine09.girth⟩,V2K14FixedAffine10.girth⟩,V2K14FixedAffine11.girth⟩,V2K14FixedAffine12.girth⟩,V2K14FixedAffine13.girth⟩

theorem affine_reservoir_zero : (V2K14Fixed.family affineRows).cycleMeasure (Ioo (4/3) (4/3+1/100)) = 0 :=
  family_zero affineRows affine_girth

end DistinctCycleLengths.V2K14Fixed
