module
public import DistinctCycleLengths.V2FixedBitMultisets
public import DistinctCycleLengths.V2FixedBitEndpoints

/-! Compare the counted two-orientation words with the archived
multiplicities. Distinct ordered bins plus equality of total counts
rule out missing bins. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open V2K14.Ledger V2K14.Ledger.FixedProfile.Affine

private theorem group_count (gs : List SlotGroup) (key : SlotGroup)
    (ordered : ∀ g∈gs,g.ends.1≤g.ends.2) (unique : (gs.map SlotGroup.ends).Nodup)
    (mem : key∈gs) : (gs.flatMap expandGroup).count key.ends=key.copies := by
  induction gs with
  | nil => simp at mem
  | cons g gs ih =>
    have ord := ordered g List.mem_cons_self
    have o : orderedPair g.ends=g.ends := Prod.ext (min_eq_left ord) (max_eq_right ord)
    have uniq := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.count_append]
    have head : (expandGroup g).count key.ends = if g.ends=key.ends then g.copies else 0 := by
      simp [expandGroup,o,List.count_replicate]
    rw [head]
    rcases List.mem_cons.mp mem with eq|tail
    · subst key
      simp only [ite_true,Nat.add_eq_left]
      apply List.count_eq_zero_of_not_mem
      intro hx
      obtain ⟨q,hq,hin⟩ := List.mem_flatMap.mp hx
      have oq := ordered q (List.mem_cons_of_mem _ hq)
      have ex : orderedPair q.ends=q.ends := Prod.ext (min_eq_left oq) (max_eq_right oq)
      have eq : g.ends=q.ends := by simpa [expandGroup,ex] using (List.eq_of_mem_replicate hin)
      exact uniq.1 (List.mem_map.mpr ⟨q,hq,eq.symm⟩)
    · have ne : g.ends ≠ key.ends := fun e => uniq.1 (List.mem_map.mpr ⟨key,tail,e.symm⟩)
      simp [ne,ih (fun q hq => ordered q (List.mem_cons_of_mem _ hq)) uniq.2 tail]

theorem profile_perm (rank base tape : Nat) (cols : List Nat) (pair : Nat→Nat×Nat)
    (gs : List SlotGroup)
    (bounds : ∀j<2^rank,(pair j).1<base)
    (reads : ∀j<2^rank,readColumns j cols=radix base (pair j))
    (legal : ∀ g∈gs,g.ends.1≤g.ends.2 ∧ g.ends.2<base)
    (unique : (gs.map SlotGroup.ends).Nodup)
    (total : countTape rank tape=(gs.map SlotGroup.copies).sum)
    (bins : ∀g∈gs,occurrences rank base cols tape g.ends.1 g.ends.2=g.copies) :
    ((livePositions rank tape).map (fun j => orderedPair (pair j))).Perm (gs.flatMap expandGroup) := by
  apply checked_counts
  · rw [List.length_map,live_length,length_groups,total]
  intro key hkey
  obtain ⟨g,hg,inside⟩ := List.mem_flatMap.mp hkey
  have order := (legal g hg).1
  have bd := (legal g hg).2
  have geq : orderedPair g.ends=g.ends := Prod.ext (min_eq_left order) (max_eq_right order)
  have eq : key=g.ends := by simpa [expandGroup,geq] using (List.eq_of_mem_replicate inside)
  subst key
  rw [group_count gs g (fun b hb => (legal b hb).1) unique hg,←bins g hg,
    occurrences_eq,livePositions,live_count]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j hj
  have inR := Finset.mem_range.mp hj
  have lo := bounds j inR
  have fij := reads j inR
  have one := radix_inj (a:=pair j) (b:=g.ends) lo (order.trans_lt bd)
  have two := radix_inj (a:=pair j) (b:=(g.ends.2,g.ends.1)) lo bd
  have ord := orderedPair_iff (pair j) g.ends.1 g.ends.2 order
  rw [fij]
  have iff : (tape.testBit j=true ∧ (radix base (pair j)=radix base g.ends ∨
      radix base (pair j)=radix base (g.ends.2,g.ends.1))) ↔
      tape.testBit j=true ∧ orderedPair (pair j)=g.ends :=
    and_congr_right (fun _ => (one.or two).trans ord.symm)
  split <;> split
  · rfl
  · rename_i yes no; exact (no (iff.mp yes)).elim
  · rename_i no yes; exact (no (iff.mpr yes)).elim
  · rfl

end DistinctCycleLengths.FixedBitSlice
