module
public import DistinctCycleLengths.V2K14SpecialSphere00
public import DistinctCycleLengths.V2K14SpecialSphere01
public import DistinctCycleLengths.V2K14SpecialSphere02
public import DistinctCycleLengths.V2K14SpecialSphere03
public import DistinctCycleLengths.V2K14SpecialSphere04
public import DistinctCycleLengths.V2K14SpecialSphere05
public import DistinctCycleLengths.V2K14SpecialSphere06
public import DistinctCycleLengths.V2K14SpecialSphere07
public import DistinctCycleLengths.V2K14SpecialSphere08
public import DistinctCycleLengths.V2K14SpecialSimplex00
public import DistinctCycleLengths.V2K14SpecialSimplex01
public import DistinctCycleLengths.V2K14SpecialSimplex02
public import DistinctCycleLengths.V2K14SpecialSimplex03
public import DistinctCycleLengths.V2K14SpecialSimplex04
public import DistinctCycleLengths.V2K14SpecialSimplex05
public import DistinctCycleLengths.V2K14SpecialSimplex06
public import DistinctCycleLengths.V2K14SpecialSimplex07
public import DistinctCycleLengths.V2K14SpecialProduct00
public import DistinctCycleLengths.V2K14SpecialProduct01
public import DistinctCycleLengths.V2K14SpecialTilted00

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset MeasureTheory MetricFamily V2K14.Girth

private theorem sphereFamily_zero (rs : List SphereRow) (ok : ∀ r ∈ rs, sphereClear r) :
    (sphereFamily rs).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  unfold cycleMeasure
  rw [Measure.finsetSum_apply]
  exact sum_eq_zero (fun i _ => ok rs[i] (List.getElem_mem ..))

theorem sphere_head : (sphereFamily sphereRows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  apply sphereFamily_zero
  simp only [sphereRows,List.forall_mem_cons]
  exact ⟨sphereRow00Head,sphereRow01Head,sphereRow02Head,sphereRow03Head,sphereRow04Head,sphereRow05Head,sphereRow06Head,sphereRow07Head,sphereRow08Head,sphereRow09Head,sphereRow10Head,sphereRow11Head,sphereRow12Head,sphereRow13Head,sphereRow14Head,sphereRow15Head,sphereRow16Head,sphereRow17Head,sphereRow18Head,sphereRow19Head,sphereRow20Head,sphereRow21Head,sphereRow22Head,sphereRow23Head,sphereRow24Head,sphereRow25Head,sphereRow26Head,sphereRow27Head,sphereRow28Head,sphereRow29Head,sphereRow30Head,sphereRow31Head,sphereRow32Head,sphereRow33Head,List.forall_mem_nil _⟩

private theorem productFamily_zero (rs : List ProductRow) (ok : ∀ r ∈ rs, productClear r) :
    (productFamily rs).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  unfold cycleMeasure
  rw [Measure.finsetSum_apply]
  exact sum_eq_zero (fun i _ => ok rs[i] (List.getElem_mem ..))

theorem product_head : (productFamily productRows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  apply productFamily_zero
  simp only [productRows,List.forall_mem_cons]
  exact ⟨productRow00Head,productRow01Head,productRow02Head,productRow03Head,productRow04Head,productRow05Head,List.forall_mem_nil _⟩

private theorem simplexFamily_zero (rs : List SimplexRow) (ok : ∀ r ∈ rs, simplexClear r) :
    (simplexFamily rs).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  unfold cycleMeasure
  rw [Measure.finsetSum_apply]
  exact sum_eq_zero (fun i _ => ok rs[i] (List.getElem_mem ..))

theorem simplex_head : (simplexFamily simplexRows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  apply simplexFamily_zero
  simp only [simplexRows,List.forall_mem_cons]
  exact ⟨simplexRow00Head,simplexRow01Head,simplexRow02Head,simplexRow03Head,simplexRow04Head,simplexRow05Head,simplexRow06Head,simplexRow07Head,simplexRow08Head,simplexRow09Head,simplexRow10Head,simplexRow11Head,simplexRow12Head,simplexRow13Head,simplexRow14Head,simplexRow15Head,simplexRow16Head,simplexRow17Head,simplexRow18Head,simplexRow19Head,simplexRow20Head,simplexRow21Head,simplexRow22Head,simplexRow23Head,simplexRow24Head,simplexRow25Head,simplexRow26Head,simplexRow27Head,simplexRow28Head,simplexRow29Head,List.forall_mem_nil _⟩

end DistinctCycleLengths.V2K14Fixed
