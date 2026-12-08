module
public import DistinctCycleLengths.V2K14CertifiedLedger
public import DistinctCycleLengths.V2K14PhysicalPacking
public import DistinctCycleLengths.V2K14MovingHead
public import DistinctCycleLengths.V2K14FixedGirth
public import DistinctCycleLengths.V2K14SpecialHead
public import DistinctCycleLengths.V2K14PrescribedHead

/-! None of the 4,119 graph laws spends any length in the open theta
reservoir. The supply on this interval is its full Lebesgue length. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open V2K14Fixed MetricFamily MeasureTheory

private theorem one_measure {n m} (G : Mesh.Edges m n) (μ : Measure (Fin m → ℝ)) :
    (one G μ).cycleMeasure = ∑ C ∈ Mesh.cycles G, μ.map (lengthOn C) :=
  Fintype.sum_unique _

private theorem one_zero {n m} {G : Mesh.Edges m n} {μ : Measure (Fin m → ℝ)} {B : Set ℝ}
    (h : (∑ C ∈ Mesh.cycles G, μ.map (lengthOn C)) B = 0) :
    (one G μ).cycleMeasure B = 0 := by rw [one_measure,h]

private theorem assemble_fixed
   (a : (family affineRows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0)
   (s : (sphereFamily sphereRows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0)
   (x : (simplexFamily simplexRows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0)
   (pr : (productFamily productRows).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0)
   (t : (one tiltedRow.base.graph tiltedRow.law).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0) :
   fixedFamily.cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  have hk := one_zero (B:=Set.Ioo (4/3) (4/3+1/100)) (G:=Prescribed.k33.graph) (μ:=Prescribed.k33.law) Prescribed.k33_head
  have ht := one_zero (B:=Set.Ioo (4/3) (4/3+1/100)) (G:=Prescribed.tetra.graph) (μ:=Prescribed.tetra.law) Prescribed.tetra_head
  simp only [fixedFamily,merge_cycleMeasure,Measure.add_apply,a,s,x,pr,hk,ht,t,add_zero]

private theorem tilted_supply (r : TiltedRow) (h : Girth.tiltedClear r) :
    (one r.base.graph r.law).cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := h

theorem fixed_reservoir_zero : fixedFamily.cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 :=
  assemble_fixed V2K14Fixed.affine_reservoir_zero sphere_head simplex_head product_head
    (tilted_supply tiltedRow tiltedRowHead)

theorem physical_reservoir_zero : physical.cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  have addOn (μ ν : Measure ℝ) (A : Set ℝ) (h : μ A=0) (k : ν A=0) : (μ+ν) A=0 := by
    rw [Measure.add_apply,h,k,add_zero]
  rw [physical_cycle_measure]
  exact addOn _ _ _ fixed_reservoir_zero V2K14Moving.reservoir_zero

/-- The short-supply entry of the numerical ledger is the actual unused
Lebesgue measure on this interval. -/
theorem physical_supply_equals_ledger :
    volume (Set.Ioo (4/3:ℝ) (4/3+1/100)) -
      physical.cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) =
    ENNReal.ofReal (((Ledger.baseShort - (Ledger.total Ledger.rows).head/10^23 : ℚ):ℝ)) := by
  rw [physical_reservoir_zero,tsub_zero,Ledger.certified_totals.2.2.1,Real.volume_Ioo]
  norm_num

end DistinctCycleLengths.V2K14
