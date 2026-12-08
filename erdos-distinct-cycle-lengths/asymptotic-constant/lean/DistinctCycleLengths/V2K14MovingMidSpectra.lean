module
public import DistinctCycleLengths.V2K14MovingAffine
public import DistinctCycleLengths.V2K14MidRowSpectra00
public import DistinctCycleLengths.V2K14MidRowSpectra01
public import DistinctCycleLengths.V2K14MidRowSpectra02
public import DistinctCycleLengths.V2K14MidRowSpectra03
public import DistinctCycleLengths.V2K14MidRowSpectra04
public import DistinctCycleLengths.V2K14MidRowSpectra05
public import DistinctCycleLengths.V2K14MidRowSpectra06
public import DistinctCycleLengths.V2K14MidRowSpectra07
public import DistinctCycleLengths.V2K14MidRowSpectra08
public import DistinctCycleLengths.V2K14MidRowSpectra09
public import DistinctCycleLengths.V2K14MidRowSpectra10
public import DistinctCycleLengths.V2K14MidRowSpectra11
public import DistinctCycleLengths.V2K14MidRowSpectra12
public import DistinctCycleLengths.V2K14MidRowSpectra13
public import DistinctCycleLengths.V2K14MidRowSpectra14
public import DistinctCycleLengths.V2K14MidRowSpectra15
public import DistinctCycleLengths.V2K14MidRowSpectra16
public import DistinctCycleLengths.V2K14MidRowSpectra17
public import DistinctCycleLengths.V2K14MidRowSpectra18
public import DistinctCycleLengths.V2K14MidRowSpectra19
public import DistinctCycleLengths.V2K14MidRowSpectra20
public import DistinctCycleLengths.V2K14MidRowSpectra21
public import DistinctCycleLengths.V2K14MidRowSpectra22
public import DistinctCycleLengths.V2K14MidRowSpectra23
public import DistinctCycleLengths.V2K14MidRowSpectra24

/-! The complete physical cycle lists for moving affine rows of 16 through 21 edges. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra
open V2MaskGraph V2K14Fixed Finset MeasureTheory MetricFamily

def bindings := V2K14MidRowSpectra00.bindings ++ V2K14MidRowSpectra01.bindings ++ V2K14MidRowSpectra02.bindings ++ V2K14MidRowSpectra03.bindings ++ V2K14MidRowSpectra04.bindings ++ V2K14MidRowSpectra05.bindings ++ V2K14MidRowSpectra06.bindings ++ V2K14MidRowSpectra07.bindings ++ V2K14MidRowSpectra08.bindings ++ V2K14MidRowSpectra09.bindings ++ V2K14MidRowSpectra10.bindings ++ V2K14MidRowSpectra11.bindings ++ V2K14MidRowSpectra12.bindings ++ V2K14MidRowSpectra13.bindings ++ V2K14MidRowSpectra14.bindings ++ V2K14MidRowSpectra15.bindings ++ V2K14MidRowSpectra16.bindings ++ V2K14MidRowSpectra17.bindings ++ V2K14MidRowSpectra18.bindings ++ V2K14MidRowSpectra19.bindings ++ V2K14MidRowSpectra20.bindings ++ V2K14MidRowSpectra21.bindings ++ V2K14MidRowSpectra22.bindings ++ V2K14MidRowSpectra23.bindings ++ V2K14MidRowSpectra24.bindings

theorem count : bindings.length = 526 := by
  simp [bindings,V2K14MidRowSpectra00.count,V2K14MidRowSpectra01.count,V2K14MidRowSpectra02.count,V2K14MidRowSpectra03.count,V2K14MidRowSpectra04.count,V2K14MidRowSpectra05.count,V2K14MidRowSpectra06.count,V2K14MidRowSpectra07.count,V2K14MidRowSpectra08.count,V2K14MidRowSpectra09.count,V2K14MidRowSpectra10.count,V2K14MidRowSpectra11.count,V2K14MidRowSpectra12.count,V2K14MidRowSpectra13.count,V2K14MidRowSpectra14.count,V2K14MidRowSpectra15.count,V2K14MidRowSpectra16.count,V2K14MidRowSpectra17.count,V2K14MidRowSpectra18.count,V2K14MidRowSpectra19.count,V2K14MidRowSpectra20.count,V2K14MidRowSpectra21.count,V2K14MidRowSpectra22.count,V2K14MidRowSpectra23.count,V2K14MidRowSpectra24.count]

theorem mask_count : (bindings.map (fun p => p.2.data.masks.length)).sum = 91395 := by
  norm_num [bindings,V2K14MidRowSpectra00.cycles,V2K14MidRowSpectra01.cycles,V2K14MidRowSpectra02.cycles,V2K14MidRowSpectra03.cycles,V2K14MidRowSpectra04.cycles,V2K14MidRowSpectra05.cycles,V2K14MidRowSpectra06.cycles,V2K14MidRowSpectra07.cycles,V2K14MidRowSpectra08.cycles,V2K14MidRowSpectra09.cycles,V2K14MidRowSpectra10.cycles,V2K14MidRowSpectra11.cycles,V2K14MidRowSpectra12.cycles,V2K14MidRowSpectra13.cycles,V2K14MidRowSpectra14.cycles,V2K14MidRowSpectra15.cycles,V2K14MidRowSpectra16.cycles,V2K14MidRowSpectra17.cycles,V2K14MidRowSpectra18.cycles,V2K14MidRowSpectra19.cycles,V2K14MidRowSpectra20.cycles,V2K14MidRowSpectra21.cycles,V2K14MidRowSpectra22.cycles,V2K14MidRowSpectra23.cycles,V2K14MidRowSpectra24.cycles]

theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,V2K14MidRowSpectra00.aligned,V2K14MidRowSpectra01.aligned,V2K14MidRowSpectra02.aligned,V2K14MidRowSpectra03.aligned,V2K14MidRowSpectra04.aligned,V2K14MidRowSpectra05.aligned,V2K14MidRowSpectra06.aligned,V2K14MidRowSpectra07.aligned,V2K14MidRowSpectra08.aligned,V2K14MidRowSpectra09.aligned,V2K14MidRowSpectra10.aligned,V2K14MidRowSpectra11.aligned,V2K14MidRowSpectra12.aligned,V2K14MidRowSpectra13.aligned,V2K14MidRowSpectra14.aligned,V2K14MidRowSpectra15.aligned,V2K14MidRowSpectra16.aligned,V2K14MidRowSpectra17.aligned,V2K14MidRowSpectra18.aligned,V2K14MidRowSpectra19.aligned,V2K14MidRowSpectra20.aligned,V2K14MidRowSpectra21.aligned,V2K14MidRowSpectra22.aligned,V2K14MidRowSpectra23.aligned,V2K14MidRowSpectra24.aligned]

theorem source_rows : bindings.map (fun p => p.1.sourceIndex) =
    (rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex := by
  simp [bindings,rows,V2K14MidRowSpectra00.sourceRows,V2K14MidRowSpectra01.sourceRows,V2K14MidRowSpectra02.sourceRows,V2K14MidRowSpectra03.sourceRows,V2K14MidRowSpectra04.sourceRows,V2K14MidRowSpectra05.sourceRows,V2K14MidRowSpectra06.sourceRows,V2K14MidRowSpectra07.sourceRows,V2K14MidRowSpectra08.sourceRows,V2K14MidRowSpectra09.sourceRows,V2K14MidRowSpectra10.sourceRows,V2K14MidRowSpectra11.sourceRows,V2K14MidRowSpectra12.sourceRows,V2K14MidRowSpectra13.sourceRows,V2K14MidRowSpectra14.sourceRows,V2K14MidRowSpectra15.sourceRows,V2K14MidRowSpectra16.sourceRows,V2K14MidRowSpectra17.sourceRows,V2K14MidRowSpectra18.sourceRows,V2K14MidRowSpectra19.sourceRows,V2K14MidRowSpectra20.sourceRows,V2K14MidRowSpectra21.sourceRows,V2K14MidRowSpectra22.sourceRows,V2K14MidRowSpectra23.sourceRows,V2K14MidRowSpectra24.sourceRows]

theorem actual_marginals (p : AffineRow × Spectrum.Verified) (member : p ∈ bindings) :
    ∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C) =
    (p.2.data.masks.map (fun w => p.1.band (V2XorCatalogue.decode p.1.edges w))).sum :=
  Spectrum.checked_band_sum (List.all_eq_true.mp aligned p member)

end DistinctCycleLengths.V2K14Moving.MidSpectra
