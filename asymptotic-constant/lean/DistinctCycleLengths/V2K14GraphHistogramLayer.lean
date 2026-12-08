module
public import DistinctCycleLengths.V2K14MovingLayerBound
public import DistinctCycleLengths.V2BandGroupRows

/-! Each physical affine row supplies its actual spectrum and slot counts.
Collecting these witnesses preserves source order and the multiplicity of
repeated rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram
open V2K14Fixed

private theorem collect_histograms (rs : List AffineRow)
    (all : ∀ r ∈ rs, _root_.DistinctCycleLengths.RawBasis.RowHistogram r) :
    ∃ bs : List RowMasks, bs.map Prod.fst = rs ∧
      (∀ p ∈ bs, checkedRowMasks p) ∧
      (∀ p ∈ bs, grouped (affineEnds p) (lookup p.1.sourceIndex)) := by
  induction rs with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨ms, spectrum, counts⟩ := all r List.mem_cons_self
    obtain ⟨bs, layout, spectra, groups⟩ := ih (fun a ha => all a (List.mem_cons_of_mem r ha))
    refine ⟨(r, ms) :: bs, by simp [layout], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hb
      · exact spectrum
      · exact spectra p hb
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hb
      · exact counts
      · exact groups p hb

theorem moving_of_histograms (all : ∀ r ∈ V2K14Moving.rows, _root_.DistinctCycleLengths.RawBasis.RowHistogram r) :
    CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge := by
  obtain ⟨bs,layout,spectra,groups⟩ := collect_histograms _ all
  exact moving_charge_of_spectra bs (layout ▸ List.Perm.refl _) spectra groups

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
