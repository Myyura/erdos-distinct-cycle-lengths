module
public import DistinctCycleLengths.V2BandGroupPhysical
public import DistinctCycleLengths.V2K14MovingHistogram

/-! The verified histogram is connected to the source row and to its
actual measure, including the absence of zero-width cycle bands. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis
open V2K14.Ledger V2K14Fixed V2MaskGraph

def RowHistogram (r : AffineRow) : Prop :=
  ∃ ms, checkedRowMasks (r,ms) ∧ grouped (ms.map (fun w => toSlots r (endpointPair r w)))
    (MovingHistogram.lookup r.sourceIndex)

theorem rows_append {xs ys : List AffineRow}
    (left : ∀ r ∈ xs, RowHistogram r) (right : ∀ r ∈ ys, RowHistogram r) :
    ∀ r ∈ xs ++ ys, RowHistogram r :=
  fun r hr => (List.mem_append.mp hr).elim (left r) (right r)

theorem sorted_of_strict (gs : List BandGroup)
    (h : gs.all (fun g => decide (g.ends.1 < g.ends.2))) :
    gs.all (fun g => decide (g.ends.1 ≤ g.ends.2)) := by
  apply List.all_eq_true.mpr
  exact fun g hg => decide_eq_true ((of_decide_eq_true (List.all_eq_true.mp h g hg)).le)

theorem row_histogram (r : AffineRow) (s : Spectrum.Verified) (align : Spectrum.aligned r s)
    (rv : r.valid) (den : r.edgeDen ∣ 320)
    (gs : List BandGroup) (nonflat : gs.all (fun g => decide (g.ends.1 < g.ends.2)))
    (hist : (gs.map BandGroup.toGroup) = MovingHistogram.lookup r.sourceIndex)
    (slots_eq : grouped (s.data.masks.map (fun w => toSlots r (endpointPair r w))) (gs.map BandGroup.toGroup)) :
    RowHistogram r := by
  refine ⟨s.data.masks,⟨rv,den,Spectrum.checked_band_sum align,?_⟩,hist ▸ slots_eq⟩
  intro w hw eq
  change (endpointPair r w).1 = (endpointPair r w).2 at eq
  have entry : canonicalSlots (toSlots r (endpointPair r w)) ∈
      (s.data.masks.map (fun v => toSlots r (endpointPair r v))).map canonicalSlots :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨g,hg,hit⟩ := List.mem_flatMap.mp ((List.Perm.mem_iff slots_eq).mp entry)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  have h := of_decide_eq_true (List.all_eq_true.mp nonflat b hb)
  have same := List.eq_of_mem_replicate hit
  simp [toSlots,canonicalSlots,eq,BandGroup.toGroup,min_eq_left h.le,max_eq_right h.le] at same
  exact h.ne ((congrArg Prod.fst same).symm.trans (congrArg Prod.snd same))

end DistinctCycleLengths.RawBasis
