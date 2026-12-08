module
public import DistinctCycleLengths.V2K14FixedAffine
public import DistinctCycleLengths.V2K14FixedBindings00
public import DistinctCycleLengths.V2K14FixedBindings01
public import DistinctCycleLengths.V2K14FixedBindings02
public import DistinctCycleLengths.V2K14FixedBindings03
public import DistinctCycleLengths.V2K14FixedBindings04
public import DistinctCycleLengths.V2K14FixedBindings05
public import DistinctCycleLengths.V2K14FixedBindings06
public import DistinctCycleLengths.V2K14FixedBindings07
public import DistinctCycleLengths.V2K14FixedBindings08
public import DistinctCycleLengths.V2K14FixedBindings09
public import DistinctCycleLengths.V2K14FixedBindings10
public import DistinctCycleLengths.V2K14FixedBindings11
public import DistinctCycleLengths.V2K14FixedBindings12
public import DistinctCycleLengths.V2K14FixedBindings13

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum

open V2MaskGraph MetricFamily MeasureTheory Finset

def bindings := V2K14FixedBindings00.bindings ++ V2K14FixedBindings01.bindings ++ V2K14FixedBindings02.bindings ++ V2K14FixedBindings03.bindings ++ V2K14FixedBindings04.bindings ++ V2K14FixedBindings05.bindings ++ V2K14FixedBindings06.bindings ++ V2K14FixedBindings07.bindings ++ V2K14FixedBindings08.bindings ++ V2K14FixedBindings09.bindings ++ V2K14FixedBindings10.bindings ++ V2K14FixedBindings11.bindings ++ V2K14FixedBindings12.bindings ++ V2K14FixedBindings13.bindings

theorem source_rows : bindings.map Prod.fst = affineRows := by
  simp only [bindings,List.map_append,affineRows,V2K14FixedBindings00.source,V2K14FixedBindings01.source,V2K14FixedBindings02.source,V2K14FixedBindings03.source,V2K14FixedBindings04.source,V2K14FixedBindings05.source,V2K14FixedBindings06.source,V2K14FixedBindings07.source,V2K14FixedBindings08.source,V2K14FixedBindings09.source,V2K14FixedBindings10.source,V2K14FixedBindings11.source,V2K14FixedBindings12.source,V2K14FixedBindings13.source]

theorem actual_row (p : AffineRow × Spectrum.Verified) (hp : p∈bindings) :
    ∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C) =
      (p.2.data.masks.map (fun w => p.1.band (V2XorCatalogue.decode p.1.edges w))).sum := by
  have h : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
    simp [bindings,V2K14FixedBindings00.aligned,V2K14FixedBindings01.aligned,V2K14FixedBindings02.aligned,V2K14FixedBindings03.aligned,V2K14FixedBindings04.aligned,V2K14FixedBindings05.aligned,V2K14FixedBindings06.aligned,V2K14FixedBindings07.aligned,V2K14FixedBindings08.aligned,V2K14FixedBindings09.aligned,V2K14FixedBindings10.aligned,V2K14FixedBindings11.aligned,V2K14FixedBindings12.aligned,V2K14FixedBindings13.aligned]
  exact Spectrum.checked_band_sum (List.all_eq_true.mp h p hp)


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum
