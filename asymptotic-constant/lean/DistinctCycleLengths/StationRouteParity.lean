module
public import DistinctCycleLengths.StationEdgeLabels
public import DistinctCycleLengths.StationIntervals

/-! Tree path edge sets have terminal boundary and the same cost as the
corresponding simple walk, using the original edge labels. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph Mesh Mesh.Subdivision Mesh.EarCount TwoTrees
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

def TreeRow.routeSet (u v : Fin r.treeVertices) : Finset (Fin r.treeEdges) :=
  univ.filter (fun a => edgeLabel r.tree a ∈ (route r.simpleTree r.isTree u v).edges)

private theorem sum_one (c : Fin r.treeVertices → ZMod 2) {u v} (adj : r.simpleTree.Adj u v) :
    (∑ a, if s(u,v)=edgeLabel r.tree a then c (r.tree a).1+c (r.tree a).2 else 0) = c u+c v := by
  let e : r.simpleTree.edgeSet := ⟨s(u,v),adj⟩
  let a := r.treeLabel e
  have h : s(u,v)=edgeLabel r.tree a := (r.treeLabel_spec e).symm
  have inj : Function.Injective (edgeLabel r.tree) := fun i j eq =>
    r.treeLabel.symm.injective (Subtype.ext ((r.treeLabel_inverse i).trans (eq.trans (r.treeLabel_inverse j).symm)))
  rw [sum_eq_single a (fun b _ n => ite_eq_right (fun eq => n (inj (eq.symm.trans h)))) (by simp),ite_eq_left h]
  rcases Sym2.eq_iff.mp h with ⟨l,q⟩|⟨l,q⟩ <;> simp [←l,←q,add_comm]

private theorem telescope_walk (c : Fin r.treeVertices → ZMod 2) {u v} (p : r.simpleTree.Walk u v) :
    (∑ a, (p.edges.count (edgeLabel r.tree a):ZMod 2)*(c (r.tree a).1+c (r.tree a).2))=c u+c v := by
  induction p with
  | nil => simp [ZModModule.add_self]
  | @cons u w v adj p ih =>
    simp only [Walk.edges_cons,List.count_cons,Nat.cast_add,add_mul,sum_add_distrib,ih]
    have first : (∑ a, (↑(if s(u,w)=edgeLabel r.tree a then 1 else 0 : ℕ):ZMod 2)*(c (r.tree a).1+c (r.tree a).2)) =
        c u+c w := by
      convert sum_one r c adj using 1
      apply sum_congr rfl; intro a _
      by_cases eq : s(u,w)=edgeLabel r.tree a <;> simp [eq]
    simp only [beq_iff_eq,first]
    have z := ZModModule.add_self (c w)
    abel_nf at z ⊢; rw [z,zero_add]

private theorem route_counts (u v : Fin r.treeVertices) (a : Fin r.treeEdges) :
    (route r.simpleTree r.isTree u v).edges.count (edgeLabel r.tree a) =
      if a ∈ r.routeSet u v then 1 else 0 := by
  let p := route r.simpleTree r.isTree u v
  have nd : p.edges.Nodup := (route_spec ..).isTrail.edges_nodup
  by_cases hit : edgeLabel r.tree a ∈ p.edges
  · have upper := List.nodup_iff_count_le_one.mp nd (edgeLabel r.tree a)
    have lower := List.one_le_count_iff.mpr hit
    have eq : p.edges.count (edgeLabel r.tree a)=1 := by omega
    change p.edges.count (edgeLabel r.tree a) = _
    have mem : a ∈ r.routeSet u v := mem_filter.mpr ⟨mem_univ _,hit⟩
    simp [eq, mem]
  · have mem : a ∉ r.routeSet u v := fun ha => hit (mem_filter.mp ha).2
    change p.edges.count (edgeLabel r.tree a) = _
    simp [List.count_eq_zero.mpr hit, mem]

theorem TreeRow.route_boundary (u v : Fin r.treeVertices) (c : Fin r.treeVertices→ZMod 2) :
    moment r.tree (r.routeSet u v) c = c u+c v := by
  rw [← telescope_walk r c (route r.simpleTree r.isTree u v)]
  simp_rw [route_counts]
  simp [moment,ite_mul]

theorem TreeRow.route_length (u v : Fin r.treeVertices) (x : Fin m→ℝ) :
    (∑ a ∈ r.routeSet u v,x (r.edge (.inl a))) =
    r.walkCost x (route r.simpleTree r.isTree u v) := by
  unfold TreeRow.walkCost
  simp_rw [route_counts]
  simp [ite_mul]

end
end DistinctCycleLengths.Stations
