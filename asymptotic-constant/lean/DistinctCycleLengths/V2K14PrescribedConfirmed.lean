module
public import DistinctCycleLengths.V2K14PrescribedSources
public import DistinctCycleLengths.V2K14FixedAllMaxima
public import DistinctCycleLengths.V2K14FixedAllSigns

/-! Comparison with the original fixed packing on all Borel sets. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
open V2K14Fixed

theorem source207_dominated :
    sourceCycleMeasure 207 ≤ Native.sweep.rowMeasure 207 49051 :=
  bipartite_source Native.capLookup Native.native_maxima Native.native_signs

theorem source751_dominated :
    sourceCycleMeasure 751 ≤ Native.sweep.rowMeasure 751 49051 :=
  tetra_source Native.capLookup Native.native_maxima Native.native_signs

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
