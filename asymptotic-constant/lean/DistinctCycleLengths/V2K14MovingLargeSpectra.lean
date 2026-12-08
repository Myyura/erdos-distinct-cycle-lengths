module
public import DistinctCycleLengths.V2K14MovingAffine
public import DistinctCycleLengths.V2K14LargeRows00
public import DistinctCycleLengths.V2K14LargeRows01
public import DistinctCycleLengths.V2K14LargeRows02
public import DistinctCycleLengths.V2K14LargeRows03
public import DistinctCycleLengths.V2K14LargeRows04
public import DistinctCycleLengths.V2K14LargeRows05
public import DistinctCycleLengths.V2K14LargeRows06
public import DistinctCycleLengths.V2K14LargeRows07
public import DistinctCycleLengths.V2K14LargeRows08
public import DistinctCycleLengths.V2K14LargeRows09
public import DistinctCycleLengths.V2K14LargeRows10
public import DistinctCycleLengths.V2K14LargeRows11
public import DistinctCycleLengths.V2K14LargeRows12
public import DistinctCycleLengths.V2K14LargeRows13
public import DistinctCycleLengths.V2K14LargeRows14
public import DistinctCycleLengths.V2K14LargeRows15
public import DistinctCycleLengths.V2K14LargeRows16
public import DistinctCycleLengths.V2K14LargeRows17
public import DistinctCycleLengths.V2K14LargeRows18
public import DistinctCycleLengths.V2K14LargeRows19
public import DistinctCycleLengths.V2K14LargeRows20
public import DistinctCycleLengths.V2K14LargeRows21
public import DistinctCycleLengths.V2K14LargeRows22
public import DistinctCycleLengths.V2K14LargeRows23
public import DistinctCycleLengths.V2K14LargeRows24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra

open V2MaskGraph V2K14Fixed MetricFamily MeasureTheory Finset

def bindings := V2K14LargeRows00.bindings ++ V2K14LargeRows01.bindings ++ V2K14LargeRows02.bindings ++ V2K14LargeRows03.bindings ++ V2K14LargeRows04.bindings ++ V2K14LargeRows05.bindings ++ V2K14LargeRows06.bindings ++ V2K14LargeRows07.bindings ++ V2K14LargeRows08.bindings ++ V2K14LargeRows09.bindings ++ V2K14LargeRows10.bindings ++ V2K14LargeRows11.bindings ++ V2K14LargeRows12.bindings ++ V2K14LargeRows13.bindings ++ V2K14LargeRows14.bindings ++ V2K14LargeRows15.bindings ++ V2K14LargeRows16.bindings ++ V2K14LargeRows17.bindings ++ V2K14LargeRows18.bindings ++ V2K14LargeRows19.bindings ++ V2K14LargeRows20.bindings ++ V2K14LargeRows21.bindings ++ V2K14LargeRows22.bindings ++ V2K14LargeRows23.bindings ++ V2K14LargeRows24.bindings

theorem count : bindings.length = 862 := by
  simp [bindings,V2K14LargeRows00.count,V2K14LargeRows01.count,V2K14LargeRows02.count,V2K14LargeRows03.count,V2K14LargeRows04.count,V2K14LargeRows05.count,V2K14LargeRows06.count,V2K14LargeRows07.count,V2K14LargeRows08.count,V2K14LargeRows09.count,V2K14LargeRows10.count,V2K14LargeRows11.count,V2K14LargeRows12.count,V2K14LargeRows13.count,V2K14LargeRows14.count,V2K14LargeRows15.count,V2K14LargeRows16.count,V2K14LargeRows17.count,V2K14LargeRows18.count,V2K14LargeRows19.count,V2K14LargeRows20.count,V2K14LargeRows21.count,V2K14LargeRows22.count,V2K14LargeRows23.count,V2K14LargeRows24.count]

theorem source_rows : bindings.map Prod.fst = rows.filter (fun r => 21 < r.edges) := by
  simp [bindings,rows,V2K14LargeRows00.source_rows,V2K14LargeRows01.source_rows,V2K14LargeRows02.source_rows,V2K14LargeRows03.source_rows,V2K14LargeRows04.source_rows,V2K14LargeRows05.source_rows,V2K14LargeRows06.source_rows,V2K14LargeRows07.source_rows,V2K14LargeRows08.source_rows,V2K14LargeRows09.source_rows,V2K14LargeRows10.source_rows,V2K14LargeRows11.source_rows,V2K14LargeRows12.source_rows,V2K14LargeRows13.source_rows,V2K14LargeRows14.source_rows,V2K14LargeRows15.source_rows,V2K14LargeRows16.source_rows,V2K14LargeRows17.source_rows,V2K14LargeRows18.source_rows,V2K14LargeRows19.source_rows,V2K14LargeRows20.source_rows,V2K14LargeRows21.source_rows,V2K14LargeRows22.source_rows,V2K14LargeRows23.source_rows,V2K14LargeRows24.source_rows]

theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,V2K14LargeRows00.aligned,V2K14LargeRows01.aligned,V2K14LargeRows02.aligned,V2K14LargeRows03.aligned,V2K14LargeRows04.aligned,V2K14LargeRows05.aligned,V2K14LargeRows06.aligned,V2K14LargeRows07.aligned,V2K14LargeRows08.aligned,V2K14LargeRows09.aligned,V2K14LargeRows10.aligned,V2K14LargeRows11.aligned,V2K14LargeRows12.aligned,V2K14LargeRows13.aligned,V2K14LargeRows14.aligned,V2K14LargeRows15.aligned,V2K14LargeRows16.aligned,V2K14LargeRows17.aligned,V2K14LargeRows18.aligned,V2K14LargeRows19.aligned,V2K14LargeRows20.aligned,V2K14LargeRows21.aligned,V2K14LargeRows22.aligned,V2K14LargeRows23.aligned,V2K14LargeRows24.aligned]

theorem actual_marginals (p : AffineRow × Spectrum.Verified) (member : p ∈ bindings) :
    ∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C) =
      (p.2.data.masks.map (fun w => p.1.band (V2XorCatalogue.decode p.1.edges w))).sum :=
  Spectrum.checked_band_sum (List.all_eq_true.mp aligned p member)

end DistinctCycleLengths.V2K14Moving.LargeSpectra
