module
public import DistinctCycleLengths.V2FixedBitHistogram
public import DistinctCycleLengths.V2K14FixedBandPhysical

/-! A finite cut certificate, ripple carries, and a complete histogram
bound the measure of the actual labelled cycles of one source graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open Finset MeasureTheory MetricFamily V2MaskGraph V2K14Fixed RawBasis FixedBitSlice
open scoped Classical
noncomputable section

private theorem sum_subperm {α : Type} (xs ys : List α) (f : α→Measure ℝ) (h : xs.Subperm ys) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  obtain ⟨ls,p,s⟩ := List.subperm_iff.mp h
  obtain ⟨tail,q⟩ := s.exists_perm_append
  have eq := ((p.symm.trans q).map f).sum_eq
  rw [eq,List.map_append,List.sum_append]
  exact Measure.le_add_right le_rfl

private theorem map_subperm {α β : Type} {xs ys : List α} (f : α → β) (h : xs.Subperm ys) :
    (xs.map f).Subperm (ys.map f) := by
  obtain ⟨ls,p,s⟩ := List.subperm_iff.mp h
  exact List.subperm_iff.mpr ⟨ls.map f,p.map f,s.map f⟩

theorem group_measure_of_masks (r : AffineRow) (rOK : r.valid) (a : Shape) (ha : a.checked)
    (unique : (a.basis.map Prod.fst).Nodup) (actual : Spectrum.aligned r (a.complete ha unique))
    (tape base width : Nat) (encoded : List Nat)
    (sub : List.Subperm (a.complete ha unique).data.masks
      ((livePositions a.basis.length tape).map (ShapeWord a)))
    (weightOK : ∀p∈r.weights,radix base p<2^width)
    (sumOK : (r.weights.map Prod.fst).sum<base)
    (encodeEq : encoded=weighted width (terms base r.weights (fun e => column e a.basis)))
    (groups : List SlotGroup)
    (legal : ∀g∈groups,g.ends.1≤g.ends.2 ∧ g.ends.2<base)
    (different : (groups.map SlotGroup.ends).Nodup)
    (total : countTape a.basis.length tape=(groups.map SlotGroup.copies).sum)
    (bins : ∀g∈groups,occurrences a.basis.length base encoded tape g.ends.1 g.ends.2=g.copies)
    :
    ∑ C ∈ Mesh.cycles r.graph,r.law.map (lengthOn C) ≤ ((groups.flatMap expandGroup).map (integerBand r)).sum := by
  let w := ShapeWord a
  let pair := fun j => endpointPair r (w j)
  have bounded (j : Nat) (_ : j < 2^a.basis.length) : (pair j).1 < base :=
    (component_le Prod.fst r.weights (w j)).trans_lt sumOK
  have reads (j : Nat) (hj : j < 2^a.basis.length) : readColumns j encoded=radix base (pair j) := by
    rw [encodeEq]
    apply read_terms _ _ _ _ _ _ weightOK
    exact fun e _ => column_word a ha j e hj
  have hist := profile_perm a.basis.length base tape encoded pair groups bounded reads legal different total bins
  have sub' := map_subperm (fun z => orderedPair (endpointPair r z)) sub
  simp only [List.map_map,Function.comp_def] at sub'
  have final := sum_subperm _ _ (integerBand r) (sub'.trans hist.subperm)
  rw [integer_marginals rOK actual]
  simp only [List.map_map,Function.comp_def,integer_ordered,endpointPair_eq] at final
  simpa only [List.map_map,Function.comp_def] using final

theorem band_measure_of_masks (r : AffineRow) (rOK : r.valid) (a : Shape) (ha : a.checked)
    (unique : (a.basis.map Prod.fst).Nodup) (actual : Spectrum.aligned r (a.complete ha unique))
    (tape base width : Nat) (encoded : List Nat)
    (sub : List.Subperm (a.complete ha unique).data.masks
      ((livePositions a.basis.length tape).map (ShapeWord a)))
    (weightOK : ∀p∈r.weights,radix base p<2^width)
    (sumOK : (r.weights.map Prod.fst).sum<base)
    (encodeEq : encoded=weighted width (terms base r.weights (fun e => column e a.basis)))
    (tr : Trace) (s : Sweep) (v : tr.Valid s) (align : tr.Aligned r)
    (legal : ∀g∈tr.groups,g.ends.1≤g.ends.2 ∧ g.ends.2<base)
    (different : (tr.groups.map SlotGroup.ends).Nodup)
    (total : countTape a.basis.length tape=(tr.groups.map SlotGroup.copies).sum)
    (bins : ∀g∈tr.groups,occurrences a.basis.length base encoded tape g.ends.1 g.ends.2=g.copies)
    (n : Nat) (cap : Nat→Nat) (size : s.knots=n+1) (npos : 0<n) (checks : ∀j<n,rawOK s cap j) :
    ∑ C ∈ Mesh.cycles r.graph,r.law.map (lengthOn C) ≤ tr.bandMeasure s := by
  rw [←group_sum tr s v r align n cap size npos checks]
  exact group_measure_of_masks r rOK a ha unique actual tape base width encoded sub weightOK sumOK
    encodeEq tr.groups legal different total bins

theorem cut_band_measure (r : AffineRow) (rOK : r.valid) (a : Shape) (ha : a.checked)
    (unique : (a.basis.map Prod.fst).Nodup) (actual : Spectrum.aligned r (a.complete ha unique))
    (ss : Array Nat) (tape base width : Nat) (encoded : List Nat)
    (keepEq : tape=keep (2^(2^a.basis.length)-1)
      (labelled a.layout.graph (fun e => column e.val a.basis)) ss)
    (weightOK : ∀p∈r.weights,radix base p<2^width)
    (sumOK : (r.weights.map Prod.fst).sum<base)
    (encodeEq : encoded=weighted width (terms base r.weights (fun e => column e a.basis)))
    (tr : Trace) (s : Sweep) (v : tr.Valid s) (align : tr.Aligned r)
    (legal : ∀g∈tr.groups,g.ends.1≤g.ends.2 ∧ g.ends.2<base)
    (different : (tr.groups.map SlotGroup.ends).Nodup)
    (total : countTape a.basis.length tape=(tr.groups.map SlotGroup.copies).sum)
    (bins : ∀g∈tr.groups,occurrences a.basis.length base encoded tape g.ends.1 g.ends.2=g.copies)
    (n : Nat) (cap : Nat→Nat) (size : s.knots=n+1) (npos : 0<n) (checks : ∀j<n,rawOK s cap j) :
    ∑ C ∈ Mesh.cycles r.graph,r.law.map (lengthOn C) ≤ tr.bandMeasure s :=
  band_measure_of_masks r rOK a ha unique actual tape base width encoded
    (masks_subperm a ha unique _ (fun _ => rfl) ss tape keepEq) weightOK sumOK encodeEq tr s v align
    legal different total bins n cap size npos checks

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
