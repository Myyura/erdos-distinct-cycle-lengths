module
public import DistinctCycleLengths.V2K14FixedCountPairs
public import DistinctCycleLengths.V2MaskSums

/-! A binding records one physical affine row and its multiset of
non-flat endpoint pairs, including every labelled cycle. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open V2MaskGraph V2K14Fixed

structure Binding where
  index : Nat
  row : AffineRow
  spec : Spectrum.Verified
  groups : List SlotGroup

structure Binding.Valid (b : Binding) : Prop where
  aligned : Spectrum.aligned b.row b.spec
  counted : matchPairs b.row.weights b.spec.data.masks b.groups

theorem bind_cons {b : Binding} {bs : List Binding} (h : b.Valid)
    (tail : ∀ p ∈ bs,p.Valid) : ∀ p∈b::bs,p.Valid := by
  intro p hp
  exact (List.mem_cons.mp hp).elim (fun e => e ▸ h) (tail p)

theorem bind_append {bs cs : List Binding} (a : ∀p∈bs,p.Valid) (b : ∀p∈cs,p.Valid) :
    ∀p∈bs++cs,p.Valid := fun p hp => (List.mem_append.mp hp).elim (a p) (b p)

private theorem readPair (weights : List (Nat × Nat)) (w : Nat) :
    RawBasis.sumEnds weights w = (maskSum Prod.fst weights w,maskSum Prod.snd weights w) := by
  induction weights generalizing w with
  | nil => rfl
  | cons p ps ih =>
    rw [RawBasis.sumEnds,maskSum,maskSum,ih]
    split <;> simp_all

theorem Binding.groups_exact (b : Binding) (h : b.Valid) :
    (b.spec.data.masks.map (fun w => orderedPair (endpointPair b.row w))).Perm (b.groups.flatMap expandGroup) := by
  simpa only [readPair,endpointPair] using matchPairs_sound _ _ _ h.counted

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
