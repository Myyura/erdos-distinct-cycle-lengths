module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! A weighted centroid of a finite tree, with the branches computed
as actual connected components after removing one incident edge. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (T : SimpleGraph V)

def farBranch (v w : V) : Finset V := univ.filter ((T.deleteEdges {s(v,w)}).Reachable w)

omit [Fintype V] in
private theorem tree_path_length (tree : T.IsTree) {v w : V} {p : T.Walk v w} (hp : p.IsPath) :
    p.length = T.dist v w := by
  obtain ⟨q,hq,dist⟩ := tree.connected.exists_path_of_dist v w
  have eq := (tree.isAcyclic.subsingleton_path v w).elim (⟨p,hp⟩ : T.Path v w) ⟨q,hq⟩
  exact congrArg (fun z : T.Path v w => z.val.length) eq |>.trans dist

theorem far_branch_distance (tree : T.IsTree) {v w x : V} (adj : T.Adj v w) (hx : x ∈ farBranch T v w) :
    T.dist v x = T.dist w x+1 := by
  classical
  let H := T.deleteEdges {s(v,w)}
  obtain ⟨p,hp⟩ := ((mem_filter.mp hx).2).exists_isPath
  have cut : ¬ H.Reachable v w := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp tree.isAcyclic adj)
  have miss : v ∉ p.support := fun hv => cut ((p.takeUntil v hv).reachable.symm)
  let q : T.Walk w x := p.mapLe (deleteEdges_le _)
  have support : q.support=p.support := by simp [q,Walk.mapLe]
  have hq : q.IsPath := by simpa [Walk.isPath_def,support] using hp.support_nodup
  have hc : (Walk.cons adj q).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq,support ▸ miss⟩
  have dv := tree_path_length T tree hc
  have dw := tree_path_length T tree hq
  simpa [dw] using dv.symm

theorem weighted_tree_centroid (tree : T.IsTree) (weight : V → ℕ) :
    ∃ v : V, ∀ w, T.Adj v w → 2*(∑ x ∈ farBranch T v w,weight x) ≤ ∑ x,weight x := by
  classical
  let f (v : V) := ∑ x,weight x*T.dist v x
  have : Nonempty V := tree.connected.nonempty
  obtain ⟨v,_,minv⟩ := exists_min_image (univ : Finset V) f univ_nonempty
  refine ⟨v,?_⟩
  intro w adj
  let A := farBranch T v w
  let B := univ \ A
  have dis : Disjoint A B := disjoint_left.mpr (fun _ h he => (mem_sdiff.mp he).2 h)
  have cover : A ∪ B = univ := union_sdiff_of_subset (subset_univ _)
  have split (g : V → ℕ) : (∑ x,g x) = (∑ x ∈ A,g x) + ∑ x ∈ B,g x := by
    rw [←sum_union dis,cover]
  have smaller : (∑ x ∈ A, weight x*T.dist w x) + ∑ x ∈ A,weight x =
      ∑ x ∈ A,weight x*T.dist v x := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [far_branch_distance T tree adj hx,Nat.mul_add,Nat.mul_one]
  have larger : (∑ x ∈ B, weight x*T.dist w x) ≤
      (∑ x ∈ B, weight x*T.dist v x) + ∑ x ∈ B,weight x := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    have tri := tree.connected.dist_triangle (u := w) (v := v) (w := x)
    rw [dist_eq_one_iff_adj.mpr adj.symm] at tri
    nlinarith only [Nat.mul_le_mul_left (weight x) tri]
  have cmp := minv w (mem_univ _)
  change (∑ x,weight x*T.dist v x) ≤ ∑ x,weight x*T.dist w x at cmp
  rw [split,split (fun x => weight x*T.dist w x)] at cmp
  rw [split weight]
  change 2*(∑ x ∈ A,weight x) ≤ _
  omega

end DistinctCycleLengths.Structure
