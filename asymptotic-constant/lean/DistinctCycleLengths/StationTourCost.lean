module
public import DistinctCycleLengths.StationTour
public import DistinctCycleLengths.StationHullVertices
public import Mathlib.MeasureTheory.Function.Floor

/-! Costs of prefixes of a fixed tree tour give measurable interval labels.
For attachment points in the same interval, the actual simple tree path
costs less than the interval width. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph Mesh Mesh.Subdivision MetricFamily TwoTrees MeasureTheory
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

def TreeRow.walkCost (x : Fin m → ℝ) {u v : Fin r.treeVertices} (p : r.simpleTree.Walk u v) : ℝ :=
  ∑ a, (p.edges.count (edgeLabel r.tree a):ℝ)*x (r.edge (.inl a))

theorem TreeRow.walkCost_measurable {u v : Fin r.treeVertices} (p : r.simpleTree.Walk u v) :
    Measurable (fun x => r.walkCost x p) := by exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)

theorem TreeRow.walkCost_nonneg {x : Fin m→ℝ} (pos : ∀ a, 0≤x a) {u v} (p : r.simpleTree.Walk u v) :
    0≤r.walkCost x p := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pos _)

theorem TreeRow.walkCost_add (x : Fin m→ℝ) {u v w} (p : r.simpleTree.Walk u v) (q : r.simpleTree.Walk v w) :
    r.walkCost x (p.append q)=r.walkCost x p+r.walkCost x q := by
  simp [TreeRow.walkCost,Walk.edges_append,List.count_append,add_mul,sum_add_distrib]

theorem TreeRow.route_cost_le {x : Fin m → ℝ} (pos : ∀ a, 0≤x a) {u v} (p : r.simpleTree.Walk u v) :
    r.walkCost x (route r.simpleTree r.isTree u v) ≤ r.walkCost x p := by
  let q := route r.simpleTree r.isTree u v
  have eq : p.toPath.val=q := congrArg Subtype.val
    ((r.isTree.isAcyclic.subsingleton_path u v).elim p.toPath ⟨q,route_spec ..⟩)
  have inc : q.edges ⊆ p.edges := eq ▸ p.edges_toPath_subset_edges
  have nd : q.edges.Nodup := (route_spec ..).isTrail.edges_nodup
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right _ (pos _)
  apply Nat.cast_le.mpr
  by_cases h : edgeLabel r.tree a ∈ q.edges
  · have low := List.one_le_count_iff.mpr (inc h)
    have high := List.nodup_iff_count_le_one.mp nd (edgeLabel r.tree a)
    exact high.trans low
  · rw [List.count_eq_zero.mpr h]; exact Nat.zero_le _

def TreeRow.tour : r.simpleTree.Walk r.root r.root :=
  (touring_walk r.simpleTree r.isTree.connected r.root).choose

def TreeRow.visit (i : Fin r.stationCount) : ℕ :=
  (Walk.mem_support_iff_exists_getVert.mp ((touring_walk r.simpleTree r.isTree.connected r.root).choose_spec.1 (r.site i))).choose

theorem TreeRow.visit_spec (i : Fin r.stationCount) : r.tour.getVert (r.visit i)=r.site i ∧ r.visit i≤r.tour.length :=
  (Walk.mem_support_iff_exists_getVert.mp ((touring_walk r.simpleTree r.isTree.connected r.root).choose_spec.1 (r.site i))).choose_spec

def TreeRow.prefixCost (x : Fin m→ℝ) (i : Fin r.stationCount) := r.walkCost x (r.tour.take (r.visit i))

def TreeRow.mark (h : ℕ) (x : Fin m→ℝ) (i : Fin r.stationCount) := ⌊r.prefixCost x i / h⌋₊

theorem TreeRow.mark_measurable (h : ℕ) (i : Fin r.stationCount) : Measurable (fun x => r.mark h x i) :=
  (r.walkCost_measurable _ |>.div_const _).nat_floor

theorem TreeRow.prefix_bound {x : Fin m→ℝ} (pos : ∀ a,0≤x a) (i : Fin r.stationCount) :
    0≤r.prefixCost x i ∧ r.prefixCost x i ≤ 2*lengthOn univ x := by
  refine ⟨r.walkCost_nonneg pos _,?_⟩
  have add := r.walkCost_add x (r.tour.take (r.visit i)) (r.tour.drop (r.visit i))
  rw [Walk.append_take_drop_eq] at add
  have partialBound : r.prefixCost x i ≤ r.walkCost x r.tour := by
    rw [add]; exact le_add_of_nonneg_right (r.walkCost_nonneg pos _)
  apply partialBound.trans
  let f (a : Fin r.treeEdges) := r.edge (Sum.inl a)
  have single : Function.Injective f := fun _ _ eq => Sum.inl.inj (r.edge.injective eq)
  have one : (∑ a,x (f a)) ≤ lengthOn univ x := by
    rw [← sum_image (fun a _ b _ eq => single eq)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pos _)
  have twice := (touring_walk r.simpleTree r.isTree.connected r.root).choose_spec.2
  change ∑ a, _ ≤ _
  calc
    _ ≤ ∑ a : Fin r.treeEdges, (2:ℝ)*x (f a) := sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast twice (edgeLabel r.tree a)) (pos _))
    _ = 2*∑ a,x (f a) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left one (by norm_num)

end
end DistinctCycleLengths.Stations
