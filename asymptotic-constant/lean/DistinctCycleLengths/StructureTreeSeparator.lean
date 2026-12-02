module
public import DistinctCycleLengths.StructureBranches

/-! An explicit balanced separator for a rigid skeleton reduced around its
apex. Each labelled edge is anchored at a vertex of the remaining spanning
tree. All nonexceptional endpoints are at distance at most one from their
anchor. This direct centroid argument avoids a separate branch-width theorem. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph
open scoped Classical
variable {I V : Type*} [Fintype I] [Fintype V]

def weightAt {A X : Type*} [Fintype A] [DecidableEq X] (own : A → X) (w : A → ℕ) (x : X) :=
  ∑ i ∈ univ.filter (fun i => own i=x),w i

theorem push_sum {A X : Type*} [Fintype A] [DecidableEq X] (own : A → X) (w : A → ℕ) (S : Finset X) :
    ∑ x ∈ S,weightAt own w x = ∑ i ∈ univ.filter (fun i => own i ∈ S),w i := by
  simp only [weightAt,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]

theorem balanced_groups {A : Type*} [DecidableEq A] (w : A → ℕ) (S : Finset A) {b : ℕ}
    (big : b ≤ 3*∑ i ∈ S,w i) (cap : ∀ i ∈ S,3*w i ≤ 2*b) :
    ∃ R ⊆ S, b ≤ 3*∑ i ∈ R,w i ∧ 3*∑ i ∈ R,w i ≤ 2*b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,big,by simp⟩
  | @insert i S hi ih =>
    by_cases s : b ≤ 3*w i
    · exact ⟨{i},singleton_subset_iff.mpr (mem_insert_self ..),by simpa using s,by simpa using cap i (mem_insert_self ..)⟩
    by_cases ds : b ≤ 3*∑ z ∈ S,w z
    · obtain ⟨R,rs,lo,h⟩ := ih ds (fun z hz => cap z (mem_insert_of_mem hz))
      exact ⟨R,rs.trans (subset_insert ..),lo,h⟩
    · exact ⟨_,Subset.rfl,big,by rw [sum_insert hi]; omega⟩

def incident {X : Type*} (g : I → X × X) (e : I) (x : X) := (g e).1=x ∨ (g e).2=x
def boundary {X : Type*} [Fintype X] (g : I → X × X) (S : Finset I) :=
  univ.filter fun x => (∃ e ∈ S,incident g e x) ∧ ∃ f ∉ S,incident g f x

def branchTag (T : SimpleGraph V) (tree : T.IsTree) (c : V) (own : I → V) (i : I) : I ⊕ V :=
  if own i=c then .inl i else .inr (direction T tree c (own i))

theorem centroid_groups (T : SimpleGraph V) (tree : T.IsTree) (own : I → V) (w : I → ℕ)
    (cap : ∀ i,3*w i ≤ 2*∑ j,w j) :
    ∃ c : V, ∃ C : Finset (I ⊕ V), let S := univ.filter (fun i => branchTag T tree c own i ∈ C)
      (3*∑ i ∈ S,w i ≤ 2*∑ j,w j) ∧ (3*∑ i ∈ univ \ S,w i ≤ 2*∑ j,w j) := by
  classical
  let b := ∑ i,w i
  obtain ⟨c,bal⟩ := weighted_tree_centroid T tree (weightAt own w)
  have total : ∑ x,weightAt own w x=b := by simp [push_sum,b]
  let tag := branchTag T tree c own
  let W := weightAt tag w
  have ttotal : ∑ z,W z=b := by simp [W,push_sum,b]
  have each (z : I ⊕ V) : 3*W z ≤ 2*b := by
    rcases z with i|v
    · have inc : univ.filter (fun e => tag e = .inl i) ⊆ {i} := by
        intro e he
        have h := (mem_filter.mp he).2
        dsimp [tag,branchTag,branchTag] at h
        split at h <;> simp_all
      have ub : W (.inl i) ≤ w i := by
        simp only [W,weightAt]
        convert (sum_le_sum_of_subset (f := w) inc) using 1
        simp
      exact (Nat.mul_le_mul_left 3 ub).trans (cap i)
    · by_cases adj : T.Adj c v
      · have major : W (.inr v) ≤ ∑ x ∈ farBranch T c v,weightAt own w x := by
          rw [push_sum]
          apply sum_le_sum_of_subset
          intro e he
          have h := (mem_filter.mp he).2
          dsimp [tag,branchTag,branchTag] at h
          split at h
          · contradiction
          · rename_i ne
            exact mem_filter.mpr ⟨mem_univ _,(Sum.inr.inj h) ▸ (direction_spec T tree ne).2⟩
        have hb := bal v adj
        rw [total] at hb
        omega
      · have empty : univ.filter (fun e => tag e = .inr v) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          have h := (mem_filter.mp he).2
          dsimp [tag,branchTag,branchTag] at h
          split at h
          · contradiction
          · rename_i ne
            exact adj ((Sum.inr.inj h) ▸ (direction_spec T tree ne).1)
        simp [W,weightAt,empty]
  obtain ⟨C,_,lo,hi⟩ := balanced_groups W univ (b := b) (by omega) (fun z _ => each z)
  let S := univ.filter (fun e => tag e ∈ C)
  have sumS : ∑ z ∈ C,W z = ∑ e ∈ S,w e := push_sum tag w C
  have complement := sum_sdiff (f := w) (subset_univ S)
  change _ = b at complement
  exact ⟨c,C,by change 3*(∑ e ∈ S,w e) ≤ 2*b; omega,
    by change 3*(∑ e ∈ univ \ S,w e) ≤ 2*b; omega⟩

theorem balanced_tree_separator (T : SimpleGraph V) [DecidableRel T.Adj] (tree : T.IsTree)
    (g : I → Option V × Option V) (bad : Finset V) (own : I → V) (w : I → ℕ)
    (near : ∀ e x,incident g e (some x) → x ∉ bad → x = own e ∨ T.Adj x (own e))
    (cap : ∀ e,3*w e ≤ 2*∑ i,w i) :
    ∃ S : Finset I, ∃ c : V,
      (3*∑ i ∈ S,w i ≤ 2*∑ i,w i) ∧ (3*∑ i ∈ univ \ S,w i ≤ 2*∑ i,w i) ∧
      (boundary g S).card ≤ bad.card + T.degree c + 2 := by
  classical
  obtain ⟨c,C,left,right⟩ := centroid_groups T tree own w cap
  let tag := branchTag T tree c own
  let S := univ.filter (fun e => tag e ∈ C)
  refine ⟨S,c,left,right,?_⟩
  let K := insert c (bad ∪ T.neighborFinset c)
  let B := insert none (K.image some)
  have inc : boundary g S ⊆ B := by
    intro z hz
    rcases z with _|x
    · exact mem_insert_self ..
    by_contra missing
    have hx : x ∉ K := fun h => missing (mem_insert_of_mem (mem_image_of_mem _ h))
    have xc : x ≠ c := fun h => hx (h ▸ mem_insert_self ..)
    have good : x ∉ bad := fun h => hx (mem_insert_of_mem (mem_union_left _ h))
    have away : ¬ T.Adj x c := fun h => hx (mem_insert_of_mem (mem_union_right _ ((T.mem_neighborFinset _ _).mpr h.symm)))
    have fixed (e : I) (he : incident g e (some x)) : tag e = .inr (direction T tree c x) := by
      rcases near e x he good with eq|adj
      · simp [tag,branchTag,←eq,xc]
      · have ne : own e ≠ c := fun eq => away (eq ▸ adj)
        simp [tag,branchTag,ne,(direction_agrees T tree xc ne adj).symm]
    obtain ⟨⟨e,he,ie⟩,f,hf,jf⟩ := (mem_filter.mp hz).2
    exact hf (mem_filter.mpr ⟨mem_univ _,(fixed f jf).trans (fixed e ie).symm ▸ (mem_filter.mp he).2⟩)
  have hB := card_insert_le none (K.image some)
  have hC := card_insert_le c (bad ∪ T.neighborFinset c)
  have hU := card_union_le bad (T.neighborFinset c)
  have hI := card_image_le (s := K) (f := some)
  have all := card_le_card inc
  rw [T.card_neighborFinset_eq_degree] at hU
  change B.card ≤ (K.image some).card+1 at hB
  change K.card ≤ (bad ∪ T.neighborFinset c).card+1 at hC
  omega

end DistinctCycleLengths.Structure
