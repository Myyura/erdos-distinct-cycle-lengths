module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2RawSpectraSound
public import DistinctCycleLengths.V2RawCube
public import DistinctCycleLengths.V2K14GroupCharges
public import Mathlib.Data.List.Perm.Basic

/-! Exact agreement of a labelled cycle spectrum with its histogram.
A successful marking pass is a bijection between the listed occurrences
and the selected cycle-space words; every occurrence has its claimed slots. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis
open V2K14.Ledger V2K14Fixed V2MaskGraph

theorem wordAt_eq (fs : List (ℕ×ℕ)) {i : ℕ} (bound : i < (words fs).length) :
    (words fs)[i] = wordAt fs i := by
  induction fs generalizing i with
  | nil => simp_all [words,wordAt]
  | cons p fs ih =>
    change i < (words fs ++ (words fs).map _).length at bound
    change (words fs ++ (words fs).map _)[i] = _
    by_cases small : i < (words fs).length
    · rw [List.getElem_append_left small,ih small,wordAt]
      simp [← words_length,small]
    · have b : i-(words fs).length < (words fs).length := by
        simp only [List.length_append,List.length_map] at bound; omega
      rw [List.getElem_append_right (Nat.le_of_not_gt small),List.getElem_map,ih b,wordAt,←words_length]
      simp [small]

theorem mem_indices {n t i : ℕ} : i ∈ indices n t ↔ i < n ∧ t.testBit i = true := by
  induction n generalizing t i with
  | zero => simp [indices]
  | succ n ih =>
    cases i with
    | zero => by_cases h : t.testBit 0 <;> simp [indices,h]
    | succ i =>
      by_cases h : t.testBit 0 <;> simp [indices,h,ih,Nat.testBit_shiftRight,Nat.add_comm]

theorem indices_nodup (n t : ℕ) : (indices n t).Nodup := by
  induction n generalizing t with
  | zero => simp [indices]
  | succ n ih =>
    have tail := (ih (t >>> 1)).map Nat.succ_injective
    by_cases h : t.testBit 0 <;> simp [indices,h,tail]

theorem chosen_values (ws : List ℕ) (t : ℕ) (f : ℕ → ℕ)
    (values : ∀ i (b : i < ws.length), ws[i] = f i) :
    chosen ws t = (indices ws.length t).map f := by
  induction ws generalizing t f with
  | nil => rfl
  | cons w ws ih =>
    have head : w = f 0 := values 0 (by simp)
    have tail := ih (t >>> 1) (fun i => f (i+1)) (fun i b => values (i+1) (by simpa using b))
    by_cases bit : t.testBit 0 <;> simp [chosen,indices,bit,head,tail,List.map_map,Function.comp_def]

theorem marks_sound {xs : List ℕ} {used final : ℕ} (h : marks xs used = some final) :
    xs.Nodup ∧ (∀ i ∈ xs, used.testBit i = false) ∧
    ∀ i, final.testBit i = true ↔ used.testBit i = true ∨ i ∈ xs := by
  induction xs generalizing used with
  | nil => simp [marks] at h; subst final; simp
  | cons x xs ih =>
    rw [marks] at h
    split at h
    · contradiction
    · rename_i fresh
      obtain ⟨nd,apart,mask⟩ := ih h
      have flip (i : ℕ) : (used ||| (2^x)).testBit i = true ↔
          used.testBit i = true ∨ i=x := by
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]; tauto
      have nh : x ∉ xs := fun hx => Bool.noConfusion ((apart x hx).symm.trans ((flip x).mpr (.inr rfl)))
      refine ⟨List.nodup_cons.mpr ⟨nh,nd⟩,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact Bool.eq_false_iff.mpr fresh
        · apply Bool.eq_false_iff.mpr
          exact fun hit => Bool.noConfusion ((apart i hi).symm.trans ((flip i).mpr (.inl hit)))
      · intro i; rw [mask,flip,List.mem_cons]; tauto

def BandGroup.toGroup (g : BandGroup) : SlotGroup := ⟨g.ends,g.indices.length⟩

theorem group_perm (gs : List BandGroup) (n tape : ℕ) (f : ℕ → ℕ × ℕ)
    (marksOK : marks (gs.flatMap BandGroup.indices) 0 = some tape)
    (allOK : gs.all (groupCheck n f))
    (canonical : ∀ g ∈ gs, canonicalSlots g.ends = g.ends) :
    ((indices n tape).map f).Perm ((gs.map BandGroup.toGroup).flatMap SlotGroup.expanded) := by
  obtain ⟨nd,_,foot⟩ := marks_sound marksOK
  have match_indices := List.all_eq_true.mp allOK
  have perm : (indices n tape).Perm (gs.flatMap BandGroup.indices) := by
    apply (List.perm_ext_iff_of_nodup (indices_nodup ..) nd).mpr
    intro i
    simp only [mem_indices,foot,Nat.zero_testBit,Bool.false_eq_true,false_or]
    constructor
    · exact And.right
    · intro hi
      obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hi
      have ok := List.all_eq_true.mp (match_indices g hg) i mem
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      exact ⟨ok.1,hi⟩
  apply (perm.map f).trans
  apply List.Perm.of_eq
  simp only [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro g hg
  have eq : g.indices.map f = g.indices.map (fun _ => g.ends) := by
    apply List.map_congr_left
    intro i hi
    have ok := List.all_eq_true.mp (match_indices g hg) i hi
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    exact ok.2
  simp [eq,BandGroup.toGroup,SlotGroup.expanded,canonical g hg]

end DistinctCycleLengths.RawBasis
