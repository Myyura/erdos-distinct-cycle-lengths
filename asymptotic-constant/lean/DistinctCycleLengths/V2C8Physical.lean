module
public import DistinctCycleLengths.V2C8Raw
public import DistinctCycleLengths.V2DiagonalScalar
public import DistinctCycleLengths.V2XorCatalogue
public import DistinctCycleLengths.RigidCycleTransport

/-! A compact cyclic word describes an embedding of a polygon in the original
edge-labelled graph. Its edge mask therefore belongs to the physical cycles. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
open Finset Mesh Mesh.Subdivision RigidApex V2XorCatalogue
open V2C8Raw
noncomputable section

private theorem polygon (n : ℕ) [NeZero n] :
    Cycle (fun e : ZMod n => (e,e+1)) univ := by
  constructor
  · refine ⟨⟨0,mem_univ _⟩,?_⟩
    intro c agree
    have reach (i : ℕ) : c (i:ZMod n)=c 0 := by
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.cast_succ]; exact (agree (i:ZMod n) (mem_univ _)).symm.trans ih
    intro e _ f _
    simpa using (reach e.val).trans (reach f.val).symm
  · intro v
    right
    have second : (∑ i : ZMod n, if i+1=v then 1 else 0)=1 := by
      have h (i : ZMod n) : i+1=v ↔ i=v-1 := eq_sub_iff_add_eq.symm
      simp_rw [h];simp
    simp [degree,sum_add_distrib,second]

private theorem marked_bit (l : List ℕ) (e : ℕ) :
    (marked l).testBit e = true ↔ e ∈ l := by
  induction l with
  | nil => simp [marked]
  | cons h t ih =>
    simp only [marked,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]; tauto

private theorem fresh_nodup {seen : ℕ} {xs : List ℕ} (h : fresh seen xs = true) :
    xs.Nodup ∧ ∀ a ∈ xs, seen.testBit a = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons a xs ih =>
    simp only [fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨nd,clear⟩ := ih h.2
    have off (x : ℕ) (hx : x∈xs) : seen.testBit x = false ∧ x ≠ a := by
      have bit := clear x hx
      simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at bit
      exact ⟨bit.1, Ne.symm bit.2⟩
    refine ⟨List.nodup_cons.mpr ⟨fun ha => (off a ha).2 rfl,nd⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.1
    · exact (off x hx).1

theorem geometry {g c : ℕ} (ok : simple g c = true) :
    decode (size g) (mask c) ∈ cycles (kernelFromPacked g).graph := by
  simp only [simple,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨ed,vd⟩,bits⟩,localOK⟩,_⟩ := ok
  have ed := (fresh_nodup ed).1
  have vd := (fresh_nodup vd).1
  let : NeZero (length c) := ⟨by unfold length; omega⟩
  let efn (i : ZMod (length c)) : Fin (size g) :=
    ⟨edge c i.val,(localOK _ (ZMod.val_lt i)).1.1⟩
  let vfn (i : ZMod (length c)) : Fin (order g) :=
    ⟨V2C8Raw.vertex c i.val,(localOK _ (ZMod.val_lt i)).1.2⟩
  let ee : ZMod (length c) ↪ Fin (size g) := ⟨efn, by
    intro x y h
    exact ZMod.val_injective _ (List.inj_on_of_nodup_map ed (List.mem_range.mpr (ZMod.val_lt x))
      (List.mem_range.mpr (ZMod.val_lt y)) (congrArg Fin.val h))⟩
  let vv : ZMod (length c) ↪ Fin (order g) := ⟨vfn, by
    intro x y h
    exact ZMod.val_injective _ (List.inj_on_of_nodup_map vd (List.mem_range.mpr (ZMod.val_lt x))
      (List.mem_range.mpr (ZMod.val_lt y)) (congrArg Fin.val h))⟩
  have fix : (univ : Finset (ZMod (length c))).map ee = decode (size g) (mask c) := by
    ext i
    simp only [mem_map,mem_univ,true_and,decode,mem_filter,←bits,marked_bit,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨a,eq⟩
      exact ⟨a.val,ZMod.val_lt _,congrArg Fin.val eq⟩
    · rintro ⟨a,ha,eq⟩
      refine ⟨a,Fin.ext ?_⟩
      change edge c ((a:ZMod (length c)).val) = i.val
      rwa [ZMod.val_natCast_of_lt ha]
  apply (mem_cycles_iff ..).mpr
  rw [←fix]
  apply cycle_embedding _ _ ee vv _ (polygon _)
  intro a
  have next : (a+1).val=(a.val+1) % length c := by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
  have hit := (localOK _ (ZMod.val_lt a)).2
  rcases hit with h|h
  · left
    apply Prod.ext <;> apply Fin.ext
    · exact (congrArg Prod.fst h).symm
    · change V2C8Raw.vertex c (a+1).val = (V2C8Raw.ends g (edge c a.val)).2
      rw [next]; exact (congrArg Prod.snd h).symm
  · right
    apply Prod.ext <;> apply Fin.ext
    · exact (congrArg Prod.snd h).symm
    · change V2C8Raw.vertex c (a+1).val = (V2C8Raw.ends g (edge c a.val)).1
      rw [next]; exact (congrArg Prod.fst h).symm

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
