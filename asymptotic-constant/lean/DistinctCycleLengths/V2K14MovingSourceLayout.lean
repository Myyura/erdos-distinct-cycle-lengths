module
public import DistinctCycleLengths.V2K14MovingHistogram
public import DistinctCycleLengths.V2K14MovingSourceOrder
public import DistinctCycleLengths.V2K14MovingSource00
public import DistinctCycleLengths.V2K14MovingSource01
public import DistinctCycleLengths.V2K14MovingSource02
public import DistinctCycleLengths.V2K14MovingSource03
public import DistinctCycleLengths.V2K14MovingSource04
public import DistinctCycleLengths.V2K14MovingSource05
public import DistinctCycleLengths.V2K14MovingSource06
public import DistinctCycleLengths.V2K14MovingSource07
public import DistinctCycleLengths.V2K14MovingSource08
public import DistinctCycleLengths.V2K14MovingSource09
public import DistinctCycleLengths.V2K14MovingSource10
public import DistinctCycleLengths.V2K14MovingSource11
public import DistinctCycleLengths.V2K14MovingSource12
public import DistinctCycleLengths.V2K14MovingSource13
public import DistinctCycleLengths.V2K14MovingSource14
public import DistinctCycleLengths.V2K14MovingSource15
public import DistinctCycleLengths.V2K14MovingSource16
public import DistinctCycleLengths.V2K14MovingSource17
public import DistinctCycleLengths.V2K14MovingSource18
public import DistinctCycleLengths.V2K14MovingSource19
public import DistinctCycleLengths.V2K14MovingSource20
public import DistinctCycleLengths.V2K14MovingSource21
public import DistinctCycleLengths.V2K14MovingSource22
public import DistinctCycleLengths.V2K14MovingSource23
public import DistinctCycleLengths.V2K14MovingSource24

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram
open V2K14Fixed

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem tetra_indices : Tetra.rows.map Tetra.Row.sourceIndex = tetraIds := by decide +kernel
theorem catalogue_indices : ((V2K14Moving.rows.map AffineRow.sourceIndex) ++ (Tetra.rows.map Tetra.Row.sourceIndex)).Perm (List.range 3150) := by
  simp only [V2K14Moving.rows,List.map_append,affIds00,affIds01,affIds02,affIds03,affIds04,affIds05,affIds06,affIds07,affIds08,affIds09,affIds10,affIds11,affIds12,affIds13,affIds14,affIds15,affIds16,affIds17,affIds18,affIds19,affIds20,affIds21,affIds22,affIds23,affIds24,tetra_indices]
  rw [← split_affine, ← split_tetra]
  exact List.filter_append_perm isAffine _

theorem source_layout : ((V2K14Moving.rows.map (fun r => rawLookup r.sourceIndex)) ++ (Tetra.rows.map (fun r => rawLookup r.sourceIndex))).Perm catalogueRows := by
  have cover : (List.range 3150).map rawLookup = catalogueRows := by
    rw [indexRanges]
    simp only [List.map_append,lookupBlock00,lookupBlock01,lookupBlock02,lookupBlock03,lookupBlock04,lookupBlock05,lookupBlock06,lookupBlock07,lookupBlock08,lookupBlock09,lookupBlock10,lookupBlock11,lookupBlock12,lookupBlock13,lookupBlock14,lookupBlock15,lookupBlock16,lookupBlock17,lookupBlock18,lookupBlock19,lookupBlock20,lookupBlock21,lookupBlock22,lookupBlock23,lookupBlock24,catalogueRows]
  have h := catalogue_indices.map rawLookup
  simpa only [List.map_append,List.map_map,Function.comp_def,cover] using h

theorem affine_mass_checked (r : AffineRow) (hr : r∈V2K14Moving.rows) : rowMass r = mass (rawLookup r.sourceIndex) := by
  have h : V2K14Moving.rows.all (fun r => decide (rowMass r = mass (rawLookup r.sourceIndex))) = true := by
    simp [V2K14Moving.rows,mass00,mass01,mass02,mass03,mass04,mass05,mass06,mass07,mass08,mass09,mass10,mass11,mass12,mass13,mass14,mass15,mass16,mass17,mass18,mass19,mass20,mass21,mass22,mass23,mass24]
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

def tetraMatches (r : Tetra.Row) : Bool := decide (r.mass = mass (rawLookup r.sourceIndex)) &&
  ((tetraEnds r).map canonicalSlots).isPerm ((lookup r.sourceIndex).flatMap SlotGroup.expanded)

theorem tetra_matches : Tetra.rows.all tetraMatches = true := by decide +kernel

theorem tetra_data (r : Tetra.Row) (hr : r∈Tetra.rows) :
    r.mass = mass (rawLookup r.sourceIndex) ∧ grouped (tetraEnds r) (lookup r.sourceIndex) := by
  have h := List.all_eq_true.mp tetra_matches r hr
  simp only [tetraMatches,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  unfold grouped
  exact List.isPerm_iff.mp h.2

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
