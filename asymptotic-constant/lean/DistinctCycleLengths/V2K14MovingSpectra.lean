module
public import DistinctCycleLengths.V2K14MovingAffine
public import DistinctCycleLengths.V2K14RowSpectra00
public import DistinctCycleLengths.V2K14RowSpectra01
public import DistinctCycleLengths.V2K14RowSpectra02
public import DistinctCycleLengths.V2K14RowSpectra03
public import DistinctCycleLengths.V2K14RowSpectra04
public import DistinctCycleLengths.V2K14RowSpectra05
public import DistinctCycleLengths.V2K14RowSpectra06
public import DistinctCycleLengths.V2K14RowSpectra07
public import DistinctCycleLengths.V2K14RowSpectra08
public import DistinctCycleLengths.V2K14RowSpectra09
public import DistinctCycleLengths.V2K14RowSpectra10
public import DistinctCycleLengths.V2K14RowSpectra11
public import DistinctCycleLengths.V2K14RowSpectra12
public import DistinctCycleLengths.V2K14RowSpectra13
public import DistinctCycleLengths.V2K14RowSpectra14
public import DistinctCycleLengths.V2K14RowSpectra15
public import DistinctCycleLengths.V2K14RowSpectra16
public import DistinctCycleLengths.V2K14RowSpectra17
public import DistinctCycleLengths.V2K14RowSpectra18
public import DistinctCycleLengths.V2K14RowSpectra19
public import DistinctCycleLengths.V2K14RowSpectra20
public import DistinctCycleLengths.V2K14RowSpectra21
public import DistinctCycleLengths.V2K14RowSpectra22
public import DistinctCycleLengths.V2K14RowSpectra23
public import DistinctCycleLengths.V2K14RowSpectra24

/-! The complete physical cycle lists for every moving affine row of at most 15 edges. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph V2K14Fixed Finset MeasureTheory MetricFamily

def bindings := V2K14RowSpectra00.bindings ++ V2K14RowSpectra01.bindings ++ V2K14RowSpectra02.bindings ++ V2K14RowSpectra03.bindings ++ V2K14RowSpectra04.bindings ++ V2K14RowSpectra05.bindings ++ V2K14RowSpectra06.bindings ++ V2K14RowSpectra07.bindings ++ V2K14RowSpectra08.bindings ++ V2K14RowSpectra09.bindings ++ V2K14RowSpectra10.bindings ++ V2K14RowSpectra11.bindings ++ V2K14RowSpectra12.bindings ++ V2K14RowSpectra13.bindings ++ V2K14RowSpectra14.bindings ++ V2K14RowSpectra15.bindings ++ V2K14RowSpectra16.bindings ++ V2K14RowSpectra17.bindings ++ V2K14RowSpectra18.bindings ++ V2K14RowSpectra19.bindings ++ V2K14RowSpectra20.bindings ++ V2K14RowSpectra21.bindings ++ V2K14RowSpectra22.bindings ++ V2K14RowSpectra23.bindings ++ V2K14RowSpectra24.bindings

theorem count : bindings.length = 1718 := by
  simp [bindings,V2K14RowSpectra00.count,V2K14RowSpectra01.count,V2K14RowSpectra02.count,V2K14RowSpectra03.count,V2K14RowSpectra04.count,V2K14RowSpectra05.count,V2K14RowSpectra06.count,V2K14RowSpectra07.count,V2K14RowSpectra08.count,V2K14RowSpectra09.count,V2K14RowSpectra10.count,V2K14RowSpectra11.count,V2K14RowSpectra12.count,V2K14RowSpectra13.count,V2K14RowSpectra14.count,V2K14RowSpectra15.count,V2K14RowSpectra16.count,V2K14RowSpectra17.count,V2K14RowSpectra18.count,V2K14RowSpectra19.count,V2K14RowSpectra20.count,V2K14RowSpectra21.count,V2K14RowSpectra22.count,V2K14RowSpectra23.count,V2K14RowSpectra24.count]

theorem mask_count : (bindings.map (fun p => p.2.data.masks.length)).sum = 53810 := by
  norm_num [bindings,V2K14RowSpectra00.cycles,V2K14RowSpectra01.cycles,V2K14RowSpectra02.cycles,V2K14RowSpectra03.cycles,V2K14RowSpectra04.cycles,V2K14RowSpectra05.cycles,V2K14RowSpectra06.cycles,V2K14RowSpectra07.cycles,V2K14RowSpectra08.cycles,V2K14RowSpectra09.cycles,V2K14RowSpectra10.cycles,V2K14RowSpectra11.cycles,V2K14RowSpectra12.cycles,V2K14RowSpectra13.cycles,V2K14RowSpectra14.cycles,V2K14RowSpectra15.cycles,V2K14RowSpectra16.cycles,V2K14RowSpectra17.cycles,V2K14RowSpectra18.cycles,V2K14RowSpectra19.cycles,V2K14RowSpectra20.cycles,V2K14RowSpectra21.cycles,V2K14RowSpectra22.cycles,V2K14RowSpectra23.cycles,V2K14RowSpectra24.cycles]

theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,V2K14RowSpectra00.aligned,V2K14RowSpectra01.aligned,V2K14RowSpectra02.aligned,V2K14RowSpectra03.aligned,V2K14RowSpectra04.aligned,V2K14RowSpectra05.aligned,V2K14RowSpectra06.aligned,V2K14RowSpectra07.aligned,V2K14RowSpectra08.aligned,V2K14RowSpectra09.aligned,V2K14RowSpectra10.aligned,V2K14RowSpectra11.aligned,V2K14RowSpectra12.aligned,V2K14RowSpectra13.aligned,V2K14RowSpectra14.aligned,V2K14RowSpectra15.aligned,V2K14RowSpectra16.aligned,V2K14RowSpectra17.aligned,V2K14RowSpectra18.aligned,V2K14RowSpectra19.aligned,V2K14RowSpectra20.aligned,V2K14RowSpectra21.aligned,V2K14RowSpectra22.aligned,V2K14RowSpectra23.aligned,V2K14RowSpectra24.aligned]

theorem source_rows : bindings.map (fun p => p.1.sourceIndex) =
    (rows.filter (fun r => r.edges ≤ 15)).map AffineRow.sourceIndex := by
  simp [bindings,rows,V2K14RowSpectra00.sourceRows,V2K14RowSpectra01.sourceRows,V2K14RowSpectra02.sourceRows,V2K14RowSpectra03.sourceRows,V2K14RowSpectra04.sourceRows,V2K14RowSpectra05.sourceRows,V2K14RowSpectra06.sourceRows,V2K14RowSpectra07.sourceRows,V2K14RowSpectra08.sourceRows,V2K14RowSpectra09.sourceRows,V2K14RowSpectra10.sourceRows,V2K14RowSpectra11.sourceRows,V2K14RowSpectra12.sourceRows,V2K14RowSpectra13.sourceRows,V2K14RowSpectra14.sourceRows,V2K14RowSpectra15.sourceRows,V2K14RowSpectra16.sourceRows,V2K14RowSpectra17.sourceRows,V2K14RowSpectra18.sourceRows,V2K14RowSpectra19.sourceRows,V2K14RowSpectra20.sourceRows,V2K14RowSpectra21.sourceRows,V2K14RowSpectra22.sourceRows,V2K14RowSpectra23.sourceRows,V2K14RowSpectra24.sourceRows]

theorem actual_marginals (p : AffineRow × Spectrum.Verified) (member : p ∈ bindings) :
    ∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C) =
    (p.2.data.masks.map (fun w => p.1.band (V2XorCatalogue.decode p.1.edges w))).sum :=
  Spectrum.checked_band_sum (List.all_eq_true.mp aligned p member)

end DistinctCycleLengths.V2K14Moving.Spectra
