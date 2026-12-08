module
public import DistinctCycleLengths.V2KernelReserveArithmetic
public import DistinctCycleLengths.V2C8Physical
import all DistinctCycleLengths.V2C8Physical

/-! Unrestricted physical edge masks for the explicit exceptional kernels. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
open Finset Mesh Mesh.Subdivision RigidApex V2XorCatalogue V2C8Raw ReserveRows
noncomputable section

theorem geometryWide {g c w : ℕ} (ok : simpleWide g c w = true) :
    decode (size g) w ∈ cycles (kernelFromPacked g).graph := by
  simp only [simpleWide,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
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
  have fix : (univ : Finset (ZMod (length c))).map ee = decode (size g) w := by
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
