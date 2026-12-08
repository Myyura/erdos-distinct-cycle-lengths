module
public import DistinctCycleLengths.V2K14MovingSpectra
public import DistinctCycleLengths.V2K14Reservoir00
public import DistinctCycleLengths.V2K14Reservoir01
public import DistinctCycleLengths.V2K14Reservoir02
public import DistinctCycleLengths.V2K14Reservoir03
public import DistinctCycleLengths.V2K14Reservoir04
public import DistinctCycleLengths.V2K14Reservoir05
public import DistinctCycleLengths.V2K14Reservoir06
public import DistinctCycleLengths.V2K14Reservoir07
public import DistinctCycleLengths.V2K14Reservoir08
public import DistinctCycleLengths.V2K14Reservoir09
public import DistinctCycleLengths.V2K14Reservoir10
public import DistinctCycleLengths.V2K14Reservoir11
public import DistinctCycleLengths.V2K14Reservoir12
public import DistinctCycleLengths.V2K14Reservoir13
public import DistinctCycleLengths.V2K14Reservoir14
public import DistinctCycleLengths.V2K14Reservoir15
public import DistinctCycleLengths.V2K14Reservoir16
public import DistinctCycleLengths.V2K14Reservoir17
public import DistinctCycleLengths.V2K14Reservoir18
public import DistinctCycleLengths.V2K14Reservoir19
public import DistinctCycleLengths.V2K14Reservoir20
public import DistinctCycleLengths.V2K14Reservoir21
public import DistinctCycleLengths.V2K14Reservoir22
public import DistinctCycleLengths.V2K14Reservoir23
public import DistinctCycleLengths.V2K14Reservoir24

/-! Ledger cycle counts and zero short-reservoir load on every selected source row. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2K14.Ledger V2MaskGraph V2K14Fixed MetricFamily MeasureTheory Finset

theorem reservoir_checks : bindings.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by
  simp [bindings,V2K14RowSpectra00.ledger,V2K14RowSpectra01.ledger,V2K14RowSpectra02.ledger,V2K14RowSpectra03.ledger,V2K14RowSpectra04.ledger,V2K14RowSpectra05.ledger,V2K14RowSpectra06.ledger,V2K14RowSpectra07.ledger,V2K14RowSpectra08.ledger,V2K14RowSpectra09.ledger,V2K14RowSpectra10.ledger,V2K14RowSpectra11.ledger,V2K14RowSpectra12.ledger,V2K14RowSpectra13.ledger,V2K14RowSpectra14.ledger,V2K14RowSpectra15.ledger,V2K14RowSpectra16.ledger,V2K14RowSpectra17.ledger,V2K14RowSpectra18.ledger,V2K14RowSpectra19.ledger,V2K14RowSpectra20.ledger,V2K14RowSpectra21.ledger,V2K14RowSpectra22.ledger,V2K14RowSpectra23.ledger,V2K14RowSpectra24.ledger]

theorem physical_ledger (p : AffineRow × Spectrum.Verified) (hp : p ∈ bindings) :
    ((V2K14.Ledger.rows[p.1.sourceIndex]?).map Totals.roles = some (Mesh.cycles p.1.graph).card) ∧
    (∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  have raw := List.all_eq_true.mp reservoir_checks p hp
  simp only [Bool.and_eq_true] at raw
  have same := List.all_eq_true.mp aligned p hp
  exact ⟨actual_roles same raw.1.2, no_reservoir_mass raw.1.1 same raw.2⟩

end DistinctCycleLengths.V2K14Moving.Spectra
