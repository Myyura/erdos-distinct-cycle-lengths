module
public import DistinctCycleLengths.V2BandGroupPhysical

/-! Use the verified circuit tape directly as the list of masks.
Its coverage theorem already identifies all cycles of the labelled graph. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis

theorem masks_on_tape (a : Shape) (h : a.checked) (u : (a.basis.map Prod.fst).Nodup)
    (t : Nat) (ok : a.tapeOK t) :
    (a.fromTape h u t ok).data.masks = (indices (2^a.basis.length) t).map (wordAt a.basis) := by
  change a.masks t = _
  have hits := chosen_values (words a.basis) t (wordAt a.basis) (fun _ b => wordAt_eq _ b)
  simpa only [Shape.masks,words_length] using hits

end DistinctCycleLengths.RawBasis
