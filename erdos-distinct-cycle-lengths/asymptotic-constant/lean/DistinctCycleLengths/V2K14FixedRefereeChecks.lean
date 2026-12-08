module
public import DistinctCycleLengths.V2K14FixedSourceBridge
public import DistinctCycleLengths.V2K14FixedAllSigns
public import DistinctCycleLengths.V2K14FixedAllMaxima
public import DistinctCycleLengths.V2K14FixedCapCharge
public import DistinctCycleLengths.V2K14FixedAffineSpectra
public import DistinctCycleLengths.V2K14SphereAll
public import DistinctCycleLengths.V2K14FixedBitBinding
public import DistinctCycleLengths.V2FixedBitThreeEdges
public import DistinctCycleLengths.V2K14FixSmallPhysical000
public import DistinctCycleLengths.V2K14FixBitPhysical059
public import DistinctCycleLengths.V2K14FixBitPhysical835

/-! Refereeable fixed-layer entry points. All 100,181 source pieces pass the sign and source-index checks.
The maximum theorem covers all 49,051 native intervals and the capacity lookup covers all 15,365
coarse cells. The following two graph-measure bounds have no hypotheses.
The second source has a vertex of degree four. The full physical
source inequalities required by `bounds_from_source_rows` appear in
its statement. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.RefereeChecks
open DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open V2MaskGraph MetricFamily Finset

theorem source114_marginals :
    ∑ C ∈ Mesh.cycles BitRows.bound59.row.graph,BitRows.bound59.row.law.map (lengthOn C) ≤
      ((BitRows.bound59.groups.flatMap expandGroup).map (integerBand BitRows.bound59.row)).sum :=
  BitRows.boundValid59.covered.marginals

theorem source898_marginals :
    ∑ C ∈ Mesh.cycles BitRows.bound835.row.graph,BitRows.bound835.row.law.map (lengthOn C) ≤
      ((BitRows.bound835.groups.flatMap expandGroup).map (integerBand BitRows.bound835.row)).sum :=
  BitRows.boundValid835.marginals

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.RefereeChecks
