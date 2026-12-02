module
public import DistinctCycleLengths.RigidTwoPaths
public import DistinctCycleLengths.RigidBGModel

/-! In the two-split case a path between the remote old ends closes
along the two marked links and the new link. Removing those three links
from its image recovers the original path. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision TwoTrees
open scoped Classical
variable {E V A X : Type*} [Fintype E] [Fintype A] [DecidableEq V] [DecidableEq X]
variable (g : E→V×V) (h : A→X×X) (u w : V) (i : E ↪ A) (j : V⊕Bool ↪ X) (r t k : A)

/-- Every counted image uses all three new edges. -/
theorem remote_path_cycles (uw : u≠w) (rt : r≠t) (rk : r≠k) (tk : t≠k)
    (away : ∀e,i e≠r ∧ i e≠t ∧ i e≠k)
    (old : ∀e,SameEnds (onEnds (fun v => j (.inl v)) (g e)) (h (i e)))
    (hr : SameEnds (j (.inl u),j (.inr false)) (h r))
    (ht : SameEnds (j (.inl w),j (.inr true)) (h t))
    (hk : SameEnds (j (.inr false),j (.inr true)) (h k)) :
    (univ.filter (PathSet g u w)).card ≤ ((cyclePairs h r t).filter (fun s => k∈s)).card := by
  classical
  let one (_ : Unit) := (false,true)
  have path : PathSet one false true univ := by
    refine ⟨⟨univ_nonempty,?_⟩,?_,?_,?_⟩
    · intro col _ e _ f _; rfl
    · simp [Mesh.Subdivision.degree,one]
    · simp [Mesh.Subdivision.degree,one]
    · intro z a b; cases z <;> contradiction
  let index : (E⊕Unit)⊕Bool → A
    | .inl (.inl e) => i e
    | .inl (.inr _) => k
    | .inr false => r
    | .inr true => t
  let emb : ((E⊕Unit)⊕Bool) ↪ A := {
    toFun := index
    inj' := by
      rintro ((a|a)|(_|_)) ((b|b)|(_|_)) eq <;>
        simp_all [index,i.injective.eq_iff,Ne.symm] }
  have inc (a) : SameEnds (onEnds j (joinedPaths g one u w false true a)) (h (emb a)) := by
    rcases a with (e|⟨⟩)|(_|_)
    · exact old e
    · exact hk
    · exact hr
    · exact ht
  let P := univ.filter (PathSet g u w)
  let C := (cyclePairs h r t).filter (fun s => k∈s)
  let lift (s : Finset E) := ((s.disjSum (univ : Finset Unit)).disjSum (univ : Finset Bool)).map emb
  have use (s : Finset E) : r∈lift s ∧ t∈lift s ∧ k∈lift s := by
    refine ⟨mem_map_of_mem emb (a:=Sum.inr false) (by simp),mem_map_of_mem emb (a:=Sum.inr true) (by simp),
      mem_map_of_mem emb (a:=Sum.inl (Sum.inr ())) (by simp)⟩
  let map (s : ↥P) : ↥C := ⟨lift s.val,by
    obtain ⟨a,b,c⟩ := use s.val
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cycle_embedding _ _ emb j inc
      (join_path_cycle g one u w false true uw Bool.false_ne_true (mem_filter.mp s.property).2 path),a,b⟩,c⟩⟩
  have inj : Function.Injective map := by
    intro a b same
    have eq := Finset.map_injective emb (congrArg Subtype.val same)
    exact Subtype.ext (by simpa [lift] using congrArg (fun s => s.toLeft.toLeft) eq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective map inj

end DistinctCycleLengths.RigidApex
