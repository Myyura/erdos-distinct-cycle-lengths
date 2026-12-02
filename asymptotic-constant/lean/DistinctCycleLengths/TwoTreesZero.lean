module

public import DistinctCycleLengths.ContractEdges

/-! Contracting all zero-length edges of the two trees. An output tree
edge disappears exactly when both copies have zero length. The quotient
uses the actual connected components of the contracted forest. -/
@[expose] public section
namespace DistinctCycleLengths.TwoTrees
open Finset
open DistinctCycleLengths.Mesh.EarCount DistinctCycleLengths.Mesh.Subdivision
open scoped BigOperators Classical

variable {A V I : Type*} {B W : I → Type*} [DecidableEq A] [DecidableEq (Private B)]

def inZero (L R : Finset A) : Finset (InE A B) := (L.disjSum R).disjSum ∅
def outZero (L R : Finset A) : Finset (OutE A B) := (L ∩ R).disjSum ∅
def keepLift (L R : Finset A) (S : Finset (OutE A B)) := lifted S \ inZero L R

private def recover (T : Finset (InE A B)) : Finset (OutE A B) :=
  (T.toLeft.toLeft ∪ T.toLeft.toRight).disjSum T.toRight

private theorem recover_keep (L R : Finset A) (S : Finset (OutE A B)) :
    recover (keepLift L R S) = S \ outZero L R := by
  ext (a|b) <;> simp [recover,keepLift,lifted,inZero,outZero]
  tauto

private theorem keep_trim (L R : Finset A) (S : Finset (OutE A B)) :
    keepLift L R (S \ outZero L R) = keepLift L R S := by
  ext ((a|a)|b) <;> simp [keepLift,lifted,inZero,outZero] <;> tauto

omit [DecidableEq (Private B)] in
private theorem recover_mono {T U : Finset (InE A B)} (h : T ⊆ U) : recover T ⊆ recover U :=
  disjSum_mono (union_subset_union (toLeft_subset_toLeft (toLeft_subset_toLeft h))
    (toRight_subset_toRight (toLeft_subset_toLeft h))) (toRight_subset_toRight h)

variable (tree : A → V × V) (site : I → V) (station : (i : I) → B i → External (W i) × External (W i))

private theorem keep_even (L R : Finset A) (S : Finset (OutE A B)) (dis : Disjoint S (outZero L R))
    (h : Circulation (shrink (collapsed tree site station) (outZero L R)) S) :
    Circulation (shrink (original tree site station) (inZero L R)) (keepLift L R S) := by
  obtain ⟨T,eq,e⟩ := lift_after_shrink _ _ _ dis h
  rw [← eq,keep_trim]
  exact drop_after_shrink _ _ _ (lift_even tree site station e)

private theorem recover_even (forest : Forest tree) (L R : Finset A) (T : Finset (InE A B))
    (dis : Disjoint T (inZero L R))
    (h : Circulation (shrink (original tree site station) (inZero L R)) T) :
    Circulation (shrink (collapsed tree site station) (outZero L R)) (recover T) ∧
      keepLift L R (recover T) = T := by
  obtain ⟨S,eq,e⟩ := lift_after_shrink _ _ _ dis h
  have he := project_even tree site station e
  have hS := lift_project_even tree site station forest e
  have ht : keepLift L R (projected S) = T := by simp only [keepLift,hS,eq]
  rw [← ht,recover_keep]
  exact ⟨drop_after_shrink _ _ _ he,keep_trim ..⟩

private theorem sdiff_eq_of_disjoint {α} [DecidableEq α] {S T : Finset α}
    (h : Disjoint S T) : S \ T = S := by ext x; have := Finset.disjoint_left.mp h; simp; tauto

/-- Lift a cycle of the contracted output to a cycle of the contracted
input. Sets are indexed by the surviving original edge IDs. -/
theorem keep_circuit (forest : Forest tree) (L R : Finset A) (S : Finset (OutE A B))
    (ds : Disjoint S (outZero L R)) (h : Circuit (shrink (collapsed tree site station) (outZero L R)) S) :
    Circuit (shrink (original tree site station) (inZero L R)) (keepLift L R S) := by
  have idS : recover (keepLift L R S) = S := (recover_keep ..).trans (sdiff_eq_of_disjoint ds)
  refine ⟨?_, keep_even tree site station L R S ds h.2.1, ?_⟩
  · by_contra! he
    have hz : recover (∅ : Finset (InE A B)) = ∅ := by ext (a|b) <;> simp [recover]
    exact h.1.ne_empty (idS.symm.trans ((congrArg recover he).trans hz))
  · intro T inc even
    have dis : Disjoint T (inZero L R) := Finset.disjoint_left.mpr (fun _ ht => (mem_sdiff.mp (inc ht)).2)
    obtain ⟨eT,hT⟩ := recover_even tree site station forest L R T dis even
    have sub := recover_mono inc
    rw [idS] at sub
    rcases h.2.2 _ sub eT with e|e
    · left; rw [←hT,e]
      ext ((a|a)|b) <;> simp [keepLift,lifted]
    · exact Or.inr (hT.symm.trans (congrArg (keepLift L R) e))

theorem keep_injective (L R : Finset A) {S T : Finset (OutE A B)} (ds : Disjoint S (outZero L R))
    (dt : Disjoint T (outZero L R)) (h : keepLift L R S = keepLift L R T) : S = T := by
  have eq := congrArg recover h
  simpa only [recover_keep,sdiff_eq_of_disjoint ds,sdiff_eq_of_disjoint dt] using eq

theorem keep_length (l r : A → ℝ) (w : Private B → ℝ) (L R : Finset A)
    (l₀ : ∀ e ∈ L, l e = 0) (r₀ : ∀ e ∈ R, r e = 0) (S : Finset (OutE A B)) :
    ∑ e ∈ keepLift L R S, inLength l r w e = ∑ e ∈ S, outLength l r w e := by
  rw [← length_lifted,keepLift]
  apply Finset.sum_subset (sdiff_subset ..)
  rintro ((e|e)|e) he hn <;> simp [he,inZero,inLength] at hn ⊢
  · exact l₀ _ hn
  · exact r₀ _ hn

@[instance_reducible] noncomputable def componentFintype {H U : Type*} [Fintype U] (G : H → U × U) :
    Fintype (Components G) := Fintype.ofSurjective (cl G) (fun q => Quot.inductionOn q (fun v => ⟨v,rfl⟩))

theorem keep_cycle [Fintype A] [Fintype V] [Fintype I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
    (forest : Forest tree) (L R : Finset A) (S : Finset (OutE A B)) (ds : Disjoint S (outZero L R))
    (h : Cycle (shrink (collapsed tree site station) (outZero L R)) S) :
    Cycle (shrink (original tree site station) (inZero L R)) (keepLift L R S) := by
  classical
  let := componentFintype (fun e : ↥(outZero L R) => collapsed tree site station e.val)
  let := componentFintype (fun e : ↥(inZero L R) => original tree site station e.val)
  exact (abstract_circuit_iff ..).mp (keep_circuit tree site station forest L R S ds
    ((abstract_circuit_iff ..).mpr h))

end DistinctCycleLengths.TwoTrees
