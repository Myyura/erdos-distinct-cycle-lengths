module
public import DistinctCycleLengths.V2K14MovingAffine
public import DistinctCycleLengths.V2K14Girth00
public import DistinctCycleLengths.V2K14Girth01
public import DistinctCycleLengths.V2K14Girth02
public import DistinctCycleLengths.V2K14Girth03
public import DistinctCycleLengths.V2K14Girth04
public import DistinctCycleLengths.V2K14Girth05
public import DistinctCycleLengths.V2K14Girth06
public import DistinctCycleLengths.V2K14Girth07
public import DistinctCycleLengths.V2K14Girth08
public import DistinctCycleLengths.V2K14Girth09
public import DistinctCycleLengths.V2K14Girth10
public import DistinctCycleLengths.V2K14Girth11
public import DistinctCycleLengths.V2K14Girth12
public import DistinctCycleLengths.V2K14Girth13
public import DistinctCycleLengths.V2K14Girth14
public import DistinctCycleLengths.V2K14Girth15
public import DistinctCycleLengths.V2K14Girth16
public import DistinctCycleLengths.V2K14Girth17
public import DistinctCycleLengths.V2K14Girth18
public import DistinctCycleLengths.V2K14Girth19
public import DistinctCycleLengths.V2K14Girth20
public import DistinctCycleLengths.V2K14Girth21
public import DistinctCycleLengths.V2K14Girth22
public import DistinctCycleLengths.V2K14Girth23
public import DistinctCycleLengths.V2K14Girth24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving
open V2K14.Girth MetricFamily MeasureTheory Finset Set

theorem affine_girth : ∀ r ∈ rows, ∃ t, checks r t := by
  simp only [rows,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨V2K14MovingAffine00.girth,V2K14MovingAffine01.girth⟩,V2K14MovingAffine02.girth⟩,V2K14MovingAffine03.girth⟩,V2K14MovingAffine04.girth⟩,V2K14MovingAffine05.girth⟩,V2K14MovingAffine06.girth⟩,V2K14MovingAffine07.girth⟩,V2K14MovingAffine08.girth⟩,V2K14MovingAffine09.girth⟩,V2K14MovingAffine10.girth⟩,V2K14MovingAffine11.girth⟩,V2K14MovingAffine12.girth⟩,V2K14MovingAffine13.girth⟩,V2K14MovingAffine14.girth⟩,V2K14MovingAffine15.girth⟩,V2K14MovingAffine16.girth⟩,V2K14MovingAffine17.girth⟩,V2K14MovingAffine18.girth⟩,V2K14MovingAffine19.girth⟩,V2K14MovingAffine20.girth⟩,V2K14MovingAffine21.girth⟩,V2K14MovingAffine22.girth⟩,V2K14MovingAffine23.girth⟩,V2K14MovingAffine24.girth⟩

theorem affine_reservoir_zero : (V2K14Fixed.family rows).cycleMeasure (Ioo (4/3) (4/3+1/100)) = 0 :=
  family_zero rows affine_girth

end DistinctCycleLengths.V2K14Moving
