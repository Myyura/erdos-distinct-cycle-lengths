module
public import DistinctCycleLengths.StationClassification
public import DistinctCycleLengths.StationPathCount

/-! Codes for internal and cross-station cycles. Each cross-station code
has at most two entries in the inventory of terminal paths seen by the
given family. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset TwoTrees Mesh.EarCount Mesh.Subdivision RigidApex
open scoped Classical
noncomputable section
variable {A V I J : Type*} {B W : I → Type*}
variable [∀ i,Fintype (B i)] [DecidableEq I] [∀ i,DecidableEq (B i)]

def occupied (s : Finset (OutE A B)) : Finset I := s.toRight.image Sigma.fst

omit [∀ i,DecidableEq (B i)] in
theorem occupied_iff {i : I} {s : Finset (OutE A B)} : i ∈ occupied s ↔ (fiber s i).Nonempty := by
  constructor
  · rintro hi
    obtain ⟨⟨j,b⟩,hb,rfl⟩ := mem_image.mp hi
    exact ⟨b,mem_fiber.mpr (mem_toRight.mp hb)⟩
  · rintro ⟨b,hb⟩
    exact mem_image.mpr ⟨⟨i,b⟩,mem_toRight.mpr (mem_fiber.mp hb),rfl⟩

def tokenCode (s : Finset (OutE A B)) : Finset ((i : I) × Finset (B i)) :=
  (occupied s).image (fun i => ⟨i,fiber s i⟩)

theorem token_iff {s : Finset (OutE A B)} (j : I) (t : Finset (B j)) :
    Sigma.mk j t ∈ tokenCode s ↔ (fiber s j).Nonempty ∧ fiber s j=t := by
  constructor
  · intro h
    obtain ⟨j',hj,eq⟩ := mem_image.mp h
    obtain rfl : j'=j := congrArg Sigma.fst eq
    exact ⟨occupied_iff.mp hj,by simpa using eq⟩
  · rintro ⟨h,rfl⟩
    exact mem_image.mpr ⟨j,occupied_iff.mpr h,rfl⟩

theorem code_recovers {s t : Finset (OutE A B)} (eq : tokenCode s=tokenCode t) (j : I) :
    fiber s j=fiber t j := by
  by_cases ne : (fiber s j).Nonempty
  · exact ((token_iff j _).mp (eq ▸ (token_iff j _).mpr ⟨ne,rfl⟩)).2.symm
  · by_cases nz : (fiber t j).Nonempty
    · exact ((token_iff j _).mp (eq.symm ▸ (token_iff j _).mpr ⟨nz,rfl⟩)).2
    · rw [not_nonempty_iff_eq_empty.mp ne,not_nonempty_iff_eq_empty.mp nz]

variable [Fintype A] [Fintype V] [Fintype I] [Fintype J] [∀ i,Fintype (W i)]
variable [DecidableEq V] [∀ i,DecidableEq (W i)]
variable (tree : A → V × V) (site : I → V) (station : (i : I) → B i → External (W i) × External (W i))

def available (s : J → Finset (OutE A B)) (i : I) : Finset (Finset (B i)) :=
  (univ.image (fun j => fiber (s j) i)).filter (PathSet (station i) (.inl false) (.inl true))

private def smallCodes {K : Type*} [DecidableEq K] (S : Finset K) := (S.powersetCard 0 ∪ S.powersetCard 1) ∪ S.powersetCard 2

private theorem small_count {K : Type*} [DecidableEq K] (S : Finset K) : (smallCodes S).card ≤ 1+S.card+S.card.choose 2 := by
  have p := card_union_le (S.powersetCard 0) (S.powersetCard 1)
  have q := card_union_le (S.powersetCard 0 ∪ S.powersetCard 1) (S.powersetCard 2)
  simp only [card_powersetCard,Nat.choose_zero_right,Nat.choose_one_right] at p q
  change _ ≤ _
  exact q.trans (Nat.add_le_add_right p _)

theorem family_count_with_internal (forest : Forest tree) (s : J → Finset (OutE A B)) (inj : Function.Injective s)
    (actual : ∀ j, Circuit (collapsed tree site station) (s j))
    (inside : (i : I) → Finset (Finset (B i)))
    (contains : ∀ j i, s j = (fiber (s j) i).map (putEdge i) → Cycle (station i) (fiber (s j) i) →
      fiber (s j) i ∈ inside i) :
    let P := ∑ i,(available station s i).card
    Fintype.card J ≤ (∑ i,(inside i).card) + (1+P+P.choose 2) := by
  let inventory := univ.sigma (available station s)
  let internal := univ.sigma inside
  let ext (z : (i : I) × Finset (B i)) := z.2.map (putEdge (A:=A) z.1)
  let C := internal.image ext
  let U := univ.filter (fun j : J => s j ∈ C)
  let V' := univ \ U
  have inCodes {j : J} (hj : j ∈ V') : tokenCode (s j) ∈ smallCodes inventory := by
    have out : s j ∉ C := fun hit => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hit⟩)
    have sub : tokenCode (s j) ⊆ inventory := by
      intro z hz
      obtain ⟨active,eq⟩ := (token_iff z.1 z.2).mp hz
      obtain ⟨whole,cyc⟩|path := classify_projection tree site station (actual j) z.1 active
      · exact (out (mem_image.mpr ⟨⟨z.1,fiber (s j) z.1⟩,mem_sigma.mpr
          ⟨mem_univ _,contains j z.1 whole cyc⟩,whole.symm⟩)).elim
      · exact mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,eq⟩,eq ▸ path⟩⟩
    have atMost : (tokenCode (s j)).card ≤ 2 := by
      unfold tokenCode
      apply card_image_le.trans
      exact occupied_station_count tree site station (actual j)
    rcases (show (tokenCode (s j)).card=0 ∨ (tokenCode (s j)).card=1 ∨ (tokenCode (s j)).card=2 by omega) with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr ⟨sub,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr ⟨sub,h⟩))
    · exact mem_union_right _ (mem_powersetCard.mpr ⟨sub,h⟩)
  let left (j : ↥U) : ↥C := ⟨s j.val,(mem_filter.mp j.property).2⟩
  let right (j : ↥V') : ↥(smallCodes inventory) := ⟨_,inCodes j.property⟩
  have li : Function.Injective left := fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq))
  have ri : Function.Injective right := by
    intro a b eq
    exact Subtype.ext (inj (private_determination tree site station forest (actual a.val).2.1 (actual b.val).2.1
      (code_recovers (congrArg Subtype.val eq))))
  have l := Fintype.card_le_of_injective left li
  have r := Fintype.card_le_of_injective right ri
  simp only [Fintype.card_coe] at l r
  have c := l.trans (card_image_le (s:=internal) (f:=ext))
  have d := r.trans (small_count inventory)
  simp only [inventory,internal,card_sigma] at c d
  have size : V'.card+U.card = Fintype.card J := by
    simpa only [card_univ] using card_sdiff_add_card_eq_card (subset_univ U)
  omega

theorem family_count (forest : Forest tree) (s : J → Finset (OutE A B)) (inj : Function.Injective s)
    (actual : ∀ j, Circuit (collapsed tree site station) (s j)) :
    let P := ∑ i,(available station s i).card
    Fintype.card J ≤ (∑ i,(allCycles (station i)).card) + (1+P+P.choose 2) :=
  family_count_with_internal tree site station forest s inj actual (fun i => allCycles (station i))
    (fun _ _ _ cyc => mem_filter.mpr ⟨mem_univ _,cyc⟩)

end
end DistinctCycleLengths.Stations
