module
public import DistinctCycleLengths.RigidSeedTheta

/-! After both poles are deleted a shortest path from the interior of one
arm to the other arms is a fresh crossbar. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.MarkedTripod
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {mark : F.Edge} (T : MarkedTripod F mark)

structure Cross (T : MarkedTripod F mark) where
  i : SeedArm
  j : SeedArm
  distinct : i≠j
  left : Fin (T.d i)
  right : Fin (T.d j)
  arc : Arc F.graph T.drawing.old T.drawing.used (T.mid i left) (T.mid j right)

theorem long_arms : ∃ i j : SeedArm, i≠j ∧ 0<T.d i ∧ 0<T.d j := by
  by_cases a : T.d none=0
  · exact ⟨some false,some true,by decide,
      Nat.pos_of_ne_zero (fun h => (by decide : (none : SeedArm)≠some false) (T.at_most_one_short a h)),
      Nat.pos_of_ne_zero (fun h => (by decide : (none : SeedArm)≠some true) (T.at_most_one_short a h))⟩
  · by_cases b : T.d (some false)=0
    · exact ⟨none,some true,by decide,Nat.pos_of_ne_zero a,
        Nat.pos_of_ne_zero (fun h => (by decide : (some false : SeedArm)≠some true) (T.at_most_one_short b h))⟩
    · exact ⟨none,some false,by decide,Nat.pos_of_ne_zero a,Nat.pos_of_ne_zero b⟩

theorem separate_arms {i j : SeedArm} (ne : i≠j) (a : Fin (T.d i)) (b : Fin (T.d j)) :
    s(T.mid i a,T.mid j b)∉T.drawing.used := by
  rintro ⟨e,eq⟩
  have xy := (T.drawing.incidence e).trans eq
  obtain ⟨h,k⟩|⟨k,h⟩ := Sym2.eq_iff.mp xy
  · have he := (start_internal poles T.d e i a).mp (T.vertex.injective h)
    have ke := (end_internal poles T.d e j b).mp (T.vertex.injective k)
    exact ne (congrArg Sigma.fst (he.symm.trans ke))
  · have he := (end_internal poles T.d e i a).mp (T.vertex.injective h)
    have ke := (start_internal poles T.d e j b).mp (T.vertex.injective k)
    exact ne (congrArg Sigma.fst (he.symm.trans ke))

theorem exists_cross : Nonempty T.Cross := by
  obtain ⟨arm,second,distinct,firstLong,secondLong⟩ := T.long_arms
  let r : Finset (Fin F.n) := {T.pole,T.tree.center.val}
  have few : r.card<3 := Nat.lt_succ_of_le ((card_insert_le ..).trans_eq (by rw [card_singleton]))
  let A : Set (Fin F.n) := {z | ∃ a : Fin (T.d arm),T.mid arm a=z}
  let B : Set (Fin F.n) := {z | ∃ j,j≠arm ∧ ∃ b : Fin (T.d j),T.mid j b=z}
  have free (i) (k : Fin (T.d i)) : T.mid i k∉r := by
    have e : T.vertex (.inr ⟨i,k⟩)≠T.vertex (.inl false) := T.vertex.injective.ne Sum.inr_ne_inl
    have f : T.vertex (.inr ⟨i,k⟩)≠T.vertex (.inl true) := T.vertex.injective.ne Sum.inr_ne_inl
    change T.mid i k≠T.pole at e
    change T.mid i k≠T.tree.center.val at f
    simpa [r] using And.intro e f
  have first : (A\(r:Set (Fin F.n))).Nonempty := ⟨_,⟨⟨0,firstLong⟩,rfl⟩,free arm ⟨0,firstLong⟩⟩
  have last : (B\(r:Set (Fin F.n))).Nonempty := ⟨_,⟨second,Ne.symm distinct,⟨0,secondLong⟩,rfl⟩,free second ⟨0,secondLong⟩⟩
  obtain ⟨_,⟨a,rfl⟩,_,⟨j,ne,b,rfl⟩,w,path,surv,hit⟩ := ear_avoiding F.graph F.rigid r few A B first last
  have apart : T.mid arm a≠T.mid j b := by
    intro h
    change T.vertex (.inr ⟨arm,a⟩)=T.vertex (.inr ⟨j,b⟩) at h
    exact ne (congrArg Sigma.fst (Sum.inr.inj (T.vertex.injective h))).symm
  have outer (x) (hx : x∈w.support) (old : x∈T.drawing.old) : x=T.mid arm a ∨ x=T.mid j b := by
    obtain ⟨(v|⟨i,k⟩),rfl⟩ := old
    · cases v with
      | false => exact (surv _ hx (mem_insert_self ..)).elim
      | true => exact (surv _ hx (mem_insert_of_mem (mem_singleton_self _))).elim
    · by_cases eq : i=arm
      · subst i;exact Or.inl ((hit _ hx).1 ⟨k,rfl⟩)
      · exact Or.inr ((hit _ hx).2 ⟨i,eq,k,rfl⟩)
  obtain ⟨arc⟩ := Arc.of_walk w path apart outer T.drawing.endpoints_used (fun _ => T.separate_arms (Ne.symm ne) a b)
  exact ⟨⟨_,_,Ne.symm ne,a,b,arc⟩⟩

end DistinctCycleLengths.RigidApex.MarkedTripod
