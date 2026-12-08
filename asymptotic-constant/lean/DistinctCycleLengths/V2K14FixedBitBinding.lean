module
public import DistinctCycleLengths.V2K14FixedBitPhysical
public import DistinctCycleLengths.V2FixedBitSheets
public import DistinctCycleLengths.V2FixedBitFastSound
public import DistinctCycleLengths.V2FixedBitSourceSound

/-! A source binding contains only finite numerical checks and the
identity of the labelled physical graph. It applies uniformly to
any checked native trace with these same endpoints and parameters. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open RawBasis V2MaskGraph V2K14Fixed FixedBitSlice Finset MetricFamily

structure CutBinding where
  row : AffineRow
  shape : Shape
  tape : Nat
  base : Nat
  width : Nat
  digits : List Nat
  groups : List SlotGroup

structure CutBinding.Valid (b : CutBinding) : Prop where
  topology : b.shape.checked
  chords : (b.shape.basis.map Prod.fst).Nodup
  graph : Spectrum.aligned b.row (b.shape.complete topology chords)
  admissible : b.row.valid
  cuts : b.tape=fullTape b.shape
  weight : b.row.weights.all (fun p => decide (radix b.base p<2^b.width))
  first : (b.row.weights.map Prod.fst).sum<b.base
  coding : b.digits=weighted b.width (codesOf b.base b.row.weights b.shape)
  legal : b.groups.all (fun g => decide (g.ends.1≤g.ends.2 ∧ g.ends.2<b.base))
  keys : orderedKeys b.base b.groups
  total : fastCount b.shape.basis.length b.tape=(b.groups.map SlotGroup.copies).sum
  counts : b.groups.all (fastSummary b.shape.basis.length b.base b.digits b.tape)

structure CutBinding.Covered (b : CutBinding) : Prop where
  topology : b.shape.checked
  chords : (b.shape.basis.map Prod.fst).Nodup
  graph : Spectrum.aligned b.row (b.shape.complete topology chords)
  admissible : b.row.valid
  masks : List.Subperm (b.shape.complete topology chords).data.masks
    ((livePositions b.shape.basis.length b.tape).map (ShapeWord b.shape))
  weight : b.row.weights.all (fun p => decide (radix b.base p<2^b.width))
  first : (b.row.weights.map Prod.fst).sum<b.base
  coding : b.digits=weighted b.width (codesOf b.base b.row.weights b.shape)
  legal : b.groups.all (fun g => decide (g.ends.1≤g.ends.2 ∧ g.ends.2<b.base))
  keys : orderedKeys b.base b.groups
  total : fastCount b.shape.basis.length b.tape=(b.groups.map SlotGroup.copies).sum
  counts : b.groups.all (fastSummary b.shape.basis.length b.base b.digits b.tape)

theorem CutBinding.Covered.marginals {b : CutBinding} (h : b.Covered) :
    ∑ C ∈ Mesh.cycles b.row.graph,b.row.law.map (lengthOn C) ≤
      ((b.groups.flatMap expandGroup).map (integerBand b.row)).sum := by
  apply group_measure_of_masks b.row h.admissible b.shape h.topology h.chords h.graph
    b.tape b.base b.width b.digits h.masks
  · exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h.weight p hp)
  · exact h.first
  · exact h.coding.trans (congrArg _ (raw_terms _ _ _))
  · exact fun g hg => of_decide_eq_true (List.all_eq_true.mp h.legal g hg)
  · exact distinct_keys _ _ h.keys
  · exact (fast_count _ _).symm.trans h.total
  · intro g hg
    simpa only [fastSummary,beq_iff_eq,fast_occurrences] using List.all_eq_true.mp h.counts g hg

theorem CutBinding.domination_of_masks (b : CutBinding) (h : b.Covered) (tr : Trace) (s : Sweep)
    (v : tr.Valid s) (align : tr.Aligned b.row) (endpoints : b.groups=tr.groups)
    (n : Nat) (cap : Nat→Nat) (size : s.knots=n+1) (npos : 0<n) (checks : ∀j<n,rawOK s cap j) :
    ∑ C ∈ Mesh.cycles b.row.graph,b.row.law.map (lengthOn C) ≤ tr.bandMeasure s := by
  apply band_measure_of_masks b.row h.admissible b.shape h.topology h.chords h.graph
    b.tape b.base b.width b.digits h.masks
  · exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h.weight p hp)
  · exact h.first
  · exact h.coding.trans (congrArg _ (raw_terms _ _ _))
  · exact v
  · exact align
  · rw [←endpoints]
    exact fun g hg => of_decide_eq_true (List.all_eq_true.mp h.legal g hg)
  · rw [←endpoints]
    exact distinct_keys _ _ h.keys
  · rw [←endpoints,←fast_count]
    exact h.total
  · rw [←endpoints]
    intro g hg
    simpa only [fastSummary,beq_iff_eq,fast_occurrences] using List.all_eq_true.mp h.counts g hg
  · exact size
  · exact npos
  · exact checks

theorem CutBinding.Valid.covered {b : CutBinding} (h : b.Valid) : b.Covered :=
  ⟨h.topology,h.chords,h.graph,h.admissible,masks_subperm b.shape h.topology h.chords
    _ (fun _ => rfl) (cutWitness b.shape) b.tape (h.cuts.trans (full_tape _)),
    h.weight,h.first,h.coding,h.legal,h.keys,h.total,h.counts⟩

theorem CutBinding.domination (b : CutBinding) (h : b.Valid) (tr : Trace) (s : Sweep)
    (v : tr.Valid s) (align : tr.Aligned b.row) (endpoints : b.groups=tr.groups)
    (n : Nat) (cap : Nat→Nat) (size : s.knots=n+1) (npos : 0<n) (checks : ∀j<n,rawOK s cap j) :
    ∑ C ∈ Mesh.cycles b.row.graph,b.row.law.map (lengthOn C) ≤ tr.bandMeasure s :=
  b.domination_of_masks h.covered tr s v align endpoints n cap size npos checks

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
