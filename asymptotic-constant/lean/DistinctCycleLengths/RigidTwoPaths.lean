module
public import DistinctCycleLengths.NetworkCycleLift
public import DistinctCycleLengths.RigidEdgePairs

/-! Two paths on disjoint vertex shores, joined by the two marked crossing
edges, give a cycle which determines both paths. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh.Subdivision TwoTrees
open scoped Classical
variable {E A V X : Type*} [DecidableEq V] [DecidableEq X]
variable (g : E → V × V) (h : A → X × X) (u v : V) (x y : X)

def joinedPaths : (E ⊕ A) ⊕ Bool → (V ⊕ X) × (V ⊕ X)
  | .inl (.inl e) => onEnds Sum.inl (g e)
  | .inl (.inr a) => onEnds Sum.inr (h a)
  | .inr false => (.inl u,.inr x)
  | .inr true => (.inl v,.inr y)

private theorem add_terminals {B W : Type*} [DecidableEq W] (H : B → W × W) (T : Finset B)
    {a b : W} (ne : a≠b) (path : PathSet H a b T) (w : W) :
    let d := degree H T w + (if a=w then 1 else 0) + (if b=w then 1 else 0)
    d=0 ∨ d=2 := by
  by_cases ha : a=w
  · subst w;simp [path.2.1,ne.symm]
  by_cases hb : b=w
  · subst w;simp [path.2.2.1,ne]
  simpa [ha,hb] using path.2.2.2 w (Ne.symm ha) (Ne.symm hb)

theorem join_path_cycle (uv : u≠v) (xy : x≠y) {L : Finset E} {R : Finset A}
    (pl : PathSet g u v L) (pr : PathSet h x y R) :
    Cycle (joinedPaths g h u v x y) ((L.disjSum R).disjSum univ) := by
  let J := joinedPaths g h u v x y
  refine ⟨⟨⟨.inr false,by simp⟩,?_⟩,?_⟩
  · intro c ok
    have left := path_port_color g L pl (c ∘ Sum.inl) (fun e he => ok (.inl (.inl e)) (by simpa using he))
    have right := path_port_color h R pr (c ∘ Sum.inr) (fun f hf => ok (.inl (.inr f)) (by simpa using hf))
    have glue : c (.inl u)=c (.inr x) := ok (.inr false) (by simp)
    have all (e) (he : e∈(L.disjSum R).disjSum (univ : Finset Bool)) : c (J e).1=c (.inl u) := by
      rcases e with (e|f)|(_|_)
      · exact left.1 e (by simpa using he)
      · exact (right.1 f (by simpa using he)).trans glue.symm
      · rfl
      · exact left.2.symm
    exact fun e he f hf => (all e he).trans (all f hf).symm
  · rintro (w|w)
    · simpa only [Mesh.Subdivision.degree,sum_disjSum,joinedPaths,onEnds,Sum.inl.injEq,reduceCtorEq,
        ite_false,zero_add,add_zero,sum_const_zero,Fintype.sum_bool,add_assoc,add_comm,add_left_comm]
        using add_terminals g L uv pl w
    · simpa only [Mesh.Subdivision.degree,sum_disjSum,joinedPaths,onEnds,Sum.inr.injEq,reduceCtorEq,
        ite_false,zero_add,add_zero,sum_const_zero,Fintype.sum_bool,add_assoc,add_comm,add_left_comm]
        using add_terminals h R xy pr w

variable [Fintype E] [Fintype A] {Z B : Type*} [Fintype B] [DecidableEq Z]
variable (H : B → Z × Z) (i : ((E ⊕ A) ⊕ Bool) ↪ B) (j : (V ⊕ X) ↪ Z)

theorem count_joined_paths (uv : u≠v) (xy : x≠y)
    (inc : ∀ e,SameEnds (onEnds j (joinedPaths g h u v x y e)) (H (i e))) :
    (univ.filter (PathSet g u v)).card*(univ.filter (PathSet h x y)).card ≤
      (cyclePairs H (i (.inr false)) (i (.inr true))).card := by
  classical
  let P := univ.filter (PathSet g u v)
  let Q := univ.filter (PathSet h x y)
  let C := cyclePairs H (i (.inr false)) (i (.inr true))
  let code (z : ↥P × ↥Q) : ↥C := ⟨((z.1.val.disjSum z.2.val).disjSum (univ : Finset Bool)).map i,by
    apply mem_filter.mpr
    refine ⟨mem_univ _,cycle_embedding _ _ i j inc (join_path_cycle g h _ _ _ _ uv xy
      (mem_filter.mp z.1.property).2 (mem_filter.mp z.2.property).2),mem_map_of_mem _ (by simp),mem_map_of_mem _ (by simp)⟩⟩
  have inj : Function.Injective code := by
    intro a b z
    have eq := map_injective i (congrArg Subtype.val z)
    have both := congrArg Finset.toLeft eq
    simp only [toLeft_disjSum] at both
    exact Prod.ext (Subtype.ext (by simpa using congrArg Finset.toLeft both))
      (Subtype.ext (by simpa using congrArg Finset.toRight both))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective code inj

end DistinctCycleLengths.RigidApex
