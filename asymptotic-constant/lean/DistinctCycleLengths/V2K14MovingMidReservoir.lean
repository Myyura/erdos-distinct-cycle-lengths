module
public import DistinctCycleLengths.V2K14MovingMidSpectra
public import DistinctCycleLengths.V2K14MidReservoir00
public import DistinctCycleLengths.V2K14MidReservoir01
public import DistinctCycleLengths.V2K14MidReservoir02
public import DistinctCycleLengths.V2K14MidReservoir03
public import DistinctCycleLengths.V2K14MidReservoir04
public import DistinctCycleLengths.V2K14MidReservoir05
public import DistinctCycleLengths.V2K14MidReservoir06
public import DistinctCycleLengths.V2K14MidReservoir07
public import DistinctCycleLengths.V2K14MidReservoir08
public import DistinctCycleLengths.V2K14MidReservoir09
public import DistinctCycleLengths.V2K14MidReservoir10
public import DistinctCycleLengths.V2K14MidReservoir11
public import DistinctCycleLengths.V2K14MidReservoir12
public import DistinctCycleLengths.V2K14MidReservoir13
public import DistinctCycleLengths.V2K14MidReservoir14
public import DistinctCycleLengths.V2K14MidReservoir15
public import DistinctCycleLengths.V2K14MidReservoir16
public import DistinctCycleLengths.V2K14MidReservoir17
public import DistinctCycleLengths.V2K14MidReservoir18
public import DistinctCycleLengths.V2K14MidReservoir19
public import DistinctCycleLengths.V2K14MidReservoir20
public import DistinctCycleLengths.V2K14MidReservoir21
public import DistinctCycleLengths.V2K14MidReservoir22
public import DistinctCycleLengths.V2K14MidReservoir23
public import DistinctCycleLengths.V2K14MidReservoir24

/-! Ledger cycle counts and zero short-reservoir load on every selected source row. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra
open V2K14.Ledger V2MaskGraph V2K14Fixed MetricFamily MeasureTheory Finset

theorem reservoir_checks : bindings.all (fun p => (p.1.valid && roleMatches p) && clearsReservoir p) := by
  simp [bindings,V2K14MidRowSpectra00.ledger,V2K14MidRowSpectra01.ledger,V2K14MidRowSpectra02.ledger,V2K14MidRowSpectra03.ledger,V2K14MidRowSpectra04.ledger,V2K14MidRowSpectra05.ledger,V2K14MidRowSpectra06.ledger,V2K14MidRowSpectra07.ledger,V2K14MidRowSpectra08.ledger,V2K14MidRowSpectra09.ledger,V2K14MidRowSpectra10.ledger,V2K14MidRowSpectra11.ledger,V2K14MidRowSpectra12.ledger,V2K14MidRowSpectra13.ledger,V2K14MidRowSpectra14.ledger,V2K14MidRowSpectra15.ledger,V2K14MidRowSpectra16.ledger,V2K14MidRowSpectra17.ledger,V2K14MidRowSpectra18.ledger,V2K14MidRowSpectra19.ledger,V2K14MidRowSpectra20.ledger,V2K14MidRowSpectra21.ledger,V2K14MidRowSpectra22.ledger,V2K14MidRowSpectra23.ledger,V2K14MidRowSpectra24.ledger]

theorem physical_ledger (p : AffineRow × Spectrum.Verified) (hp : p ∈ bindings) :
    ((V2K14.Ledger.rows[p.1.sourceIndex]?).map Totals.roles = some (Mesh.cycles p.1.graph).card) ∧
    (∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  have raw := List.all_eq_true.mp reservoir_checks p hp
  simp only [Bool.and_eq_true] at raw
  have same := List.all_eq_true.mp aligned p hp
  exact ⟨actual_roles same raw.1.2, no_reservoir_mass raw.1.1 same raw.2⟩

end DistinctCycleLengths.V2K14Moving.MidSpectra
