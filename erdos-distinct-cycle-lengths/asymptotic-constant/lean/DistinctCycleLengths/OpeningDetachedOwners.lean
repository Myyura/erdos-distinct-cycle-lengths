module
public import DistinctCycleLengths.OpeningDetachedPieces

/-! Each station in a detached assembly keeps its original owner. Whole
spokes use different children from all independently opened subtrees. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion.Detached
open Finset Mesh RigidApex TwoTrees NetworkBudget NetworkRoster Stations
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ} (Z : Frame ρ Q.nets x) (L : Layout (U:=U) Z)
variable (p : ∀i : ↥L.detached,State Q U scale (Z.child i.val).val)
variable (nl : ∀i,(Z.graph i).1≠(Z.graph i).2)

abbrev Sites := ((j : L.rows) × (L.piece j).I) ⊕ ((i : ↥L.detached) × (p i).toPieces.Slot)
def site : (Part Z L p nl).Slot → Sites Z L p
  | ⟨none,a⟩ => nomatch a
  | ⟨some (.inl j),a⟩ => .inl ⟨j,a⟩
  | ⟨some (.inr ⟨i,j⟩),a⟩ => .inr ⟨i,⟨j.val,a⟩⟩

theorem site_injective : Function.Injective (site Z L p nl) := by
  let restore : Sites Z L p → Option (Part Z L p nl).Slot
    | .inl ⟨j,a⟩ => some ⟨some (.inl j),a⟩
    | .inr ⟨i,⟨j,a⟩⟩ => some ⟨some (.inr ⟨i,⟨j,⟨a⟩⟩⟩),a⟩
  have inv (a : (Part Z L p nl).Slot) : restore (site Z L p nl a)=some a := by
    rcases a with ⟨_|(r|⟨i,j⟩),a⟩
    · exact nomatch a
    · rfl
    · rfl
  exact fun a b eq => Option.some.inj ((inv a).symm.trans ((congrArg restore eq).trans (inv b)))

def origin : Sites Z L p → Fin Z.d
  | .inl a => L.slot a
  | .inr ⟨i,_⟩ => i.val

def owner : Sites Z L p → V
  | .inl a => (Z.child (L.slot a)).val
  | .inr ⟨i,a⟩ => (p i).toPieces.owner a

theorem owner_site (a : (Part Z L p nl).Slot) :
    (Part Z L p nl).owner a=owner Z L p (site Z L p nl a) := by
  rcases a with ⟨_|(r|⟨i,j⟩),a⟩
  · exact nomatch a
  · exact L.owner ⟨r,a⟩
  · rfl

theorem descendant (a : Sites Z L p) :
    Below ρ (Z.child (origin Z L p a)).val (owner Z L p a) := by
  rcases a with a|⟨i,a⟩
  · exact .self
  · exact (p i).desc a

theorem unique_owner : Function.Injective (owner Z L p) := by
  intro a b eq
  have h := same_child Q (Z.child (origin Z L p a)).property (Z.child (origin Z L p b)).property
    (descendant Z L p a) (eq.symm ▸ descendant Z L p b)
  have same := Z.child.injective (Subtype.ext h)
  rcases a with a|⟨i,a⟩ <;> rcases b with b|⟨j,b⟩
  · exact congrArg Sum.inl (L.slot.injective same)
  · change L.slot a=j.val at same
    exact (L.slot_outside a (same.symm ▸ j.property)).elim
  · change i.val=L.slot b at same
    exact (L.slot_outside b (same ▸ i.property)).elim
  · obtain rfl : i=j := Subtype.ext same
    exact congrArg (Sum.inr ∘ Sigma.mk i) ((p i).injection eq)

theorem injective : Function.Injective (Part Z L p nl).owner := by
  intro a b eq
  rw [owner_site,owner_site] at eq
  exact site_injective Z L p nl (unique_owner Z L p eq)

theorem desc (a : (Part Z L p nl).Slot) : Below ρ x ((Part Z L p nl).owner a) := by
  rw [owner_site]
  let b := site Z L p nl a
  exact (Below.next (.self) (mem_filter.mp (Z.child (origin Z L p b)).property).2).trans (descendant Z L p b)

theorem allowed (per : ∀a,eligible Q (Z.child (L.slot a)).val) (a : (Part Z L p nl).Slot) :
    eligible Q ((Part Z L p nl).owner a) := by
  rw [owner_site]
  cases site Z L p nl a with
  | inl r => exact per r
  | inr z => exact (p z.1).permitted z.2

theorem small (a : (Part Z L p nl).Slot) : (Q.nets ((Part Z L p nl).owner a)).rank≤U^2 := by
  rw [owner_site]
  cases site Z L p nl a with
  | inl r => exact L.small r
  | inr z => exact (p z.1).small z.2

end DistinctCycleLengths.Structure.NetworkRecursion.Detached
