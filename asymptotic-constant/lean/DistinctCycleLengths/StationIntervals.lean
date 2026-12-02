module
public import DistinctCycleLengths.StationTourCost

/-! Two stations in one measurable tour interval are joined by an actual
tree path of cost less than its width. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph Mesh Mesh.Subdivision MetricFamily TwoTrees MeasureTheory
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

theorem TreeRow.cost_copy {x : Fin m→ℝ} {a b a' b'} (p : r.simpleTree.Walk a b) (ha : a=a') (hb : b=b') :
    r.walkCost x (p.copy ha hb)=r.walkCost x p := by subst a'; subst b'; rfl

theorem TreeRow.cost_reverse {x : Fin m→ℝ} {a b} (p : r.simpleTree.Walk a b) :
    r.walkCost x p.reverse=r.walkCost x p := by simp [TreeRow.walkCost]

private theorem interval_segment {x : Fin m →ℝ} {i j : Fin r.stationCount} (ordered : r.visit i ≤ r.visit j) :
    ∃ p : r.simpleTree.Walk (r.site i) (r.site j),
      r.prefixCost x j = r.prefixCost x i + r.walkCost x p := by
  let l := r.visit i
  let t := r.visit j-l
  have sum : l+t = r.visit j := Nat.add_sub_of_le ordered
  let q := (r.tour.drop l).take t
  have last : (r.tour.drop l).getVert t=r.site j := (Walk.drop_getVert ..).trans (sum ▸ (r.visit_spec j).1)
  let p := q.copy (r.visit_spec i).1 last
  refine ⟨p,?_⟩
  change r.walkCost x (r.tour.take (r.visit j)) = _+r.walkCost x (q.copy _ _)
  rw [← sum,Walk.take_add_eq,r.cost_copy,r.cost_copy,r.walkCost_add]
  rfl

theorem TreeRow.same_interval {x : Fin m →ℝ} (pos : ∀ a,0≤x a) {h : ℕ} (hp : 0<h)
    {i j : Fin r.stationCount} (same : r.mark h x i=r.mark h x j) :
    r.walkCost x (route r.simpleTree r.isTree (r.site i) (r.site j)) < h := by
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have gap {a b : Fin r.stationCount} (eq : r.mark h x a=r.mark h x b) :
      r.prefixCost x b-r.prefixCost x a < h := by
    have lower : (r.mark h x a:ℝ) ≤ r.prefixCost x a/h := Nat.floor_le (div_nonneg (r.prefix_bound pos a).1 h0.le)
    have hi : r.prefixCost x b/h < (r.mark h x b:ℝ)+1 := Nat.lt_floor_add_one _
    rw [← eq] at hi
    nlinarith only [(le_div_iff₀ h0).mp lower,(div_lt_iff₀ h0).mp hi]
  rcases le_total (r.visit i) (r.visit j) with ord|ord
  · obtain ⟨p,eq⟩ := interval_segment r (x:=x) ord
    exact (r.route_cost_le pos p).trans_lt (by linarith only [eq,gap same])
  · obtain ⟨p,eq⟩ := interval_segment r (x:=x) ord
    exact (r.route_cost_le pos p.reverse).trans_lt (by rw [r.cost_reverse]; linarith only [eq,gap same.symm])

theorem TreeRow.mark_bound {x : Fin m→ℝ} (pos : ∀ a,0≤x a) {h : ℕ} (hp : 0<h) (i : Fin r.stationCount) :
    (r.mark h x i:ℝ)*h ≤ 2*lengthOn univ x := by
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have lo := Nat.floor_le (div_nonneg (r.prefix_bound pos i).1 h0.le)
  exact ((le_div_iff₀ h0).mp lo).trans (r.prefix_bound pos i).2

end
end DistinctCycleLengths.Stations
