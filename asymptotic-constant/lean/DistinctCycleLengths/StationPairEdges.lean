module
public import DistinctCycleLengths.StationRouteParity
public import DistinctCycleLengths.StationPathParity
public import DistinctCycleLengths.StationClassification

/-! Two private terminal paths joined by the simple route between their sites. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount TwoTrees RigidApex
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)
abbrev TreeRow.Out (r : TreeRow G) := OutE (Fin r.treeEdges) (fun i => Fin (r.privateEdges i))

def TreeRow.pathPair {i j : Fin r.stationCount} (p : Finset (Fin (r.privateEdges i)))
    (q : Finset (Fin (r.privateEdges j))) : Finset r.Out :=
  ((r.routeSet (r.site i) (r.site j)).map Function.Embedding.inl ∪ p.map (putEdge i)) ∪ q.map (putEdge j)

private theorem disj_left (T : Finset (Fin r.treeEdges)) (i : Fin r.stationCount) (p : Finset (Fin (r.privateEdges i))) :
    Disjoint (T.map Function.Embedding.inl : Finset r.Out) (p.map (putEdge i)) := by
  classical
  apply disjoint_left.mpr
  rintro _ hx hy
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,eq⟩ := mem_map.mp hy
  contradiction

private theorem disj_private {i j : Fin r.stationCount} (ne : i≠j) (p : Finset (Fin (r.privateEdges i)))
    (q : Finset (Fin (r.privateEdges j))) : Disjoint (p.map (putEdge i) : Finset r.Out) (q.map (putEdge j)) := by
  apply disjoint_left.mpr
  rintro _ hx hy
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,eq⟩ := mem_map.mp hy
  exact ne (congrArg Sigma.fst (Sum.inr.inj eq)).symm

theorem TreeRow.sum_pair {U : Type*} [AddCommMonoid U] {i j : Fin r.stationCount} (ne : i≠j)
    (p : Finset (Fin (r.privateEdges i))) (q : Finset (Fin (r.privateEdges j))) (f : r.Out → U) :
    ∑ e ∈ r.pathPair p q, f e =
      (∑ a ∈ r.routeSet (r.site i) (r.site j), f (.inl a))+
      (∑ a ∈ p,f (putEdge i a))+(∑ a ∈ q,f (putEdge j a)) := by
  unfold TreeRow.pathPair
  rw [sum_union (disjoint_union_left.mpr ⟨disj_left ..,disj_private r ne p q⟩),sum_union (disj_left ..)]
  simp

set_option maxHeartbeats 500000 in
theorem TreeRow.pair_circulation {i j : Fin r.stationCount} (ne : i≠j)
    {p : Finset (Fin (r.privateEdges i))} {q : Finset (Fin (r.privateEdges j))}
    (P : PathSet (r.station i) (.inl false) (.inl true) p)
    (Q : PathSet (r.station j) (.inl false) (.inl true) q) :
    Circulation (collapsed r.tree r.site r.station) (r.pathPair p q) := by
  intro x
  rw [moment,r.sum_pair ne p q]
  change (moment r.tree (r.routeSet (r.site i) (r.site j)) (fun a => x (.inl (some a))) +
      moment (r.station i) p (x ∘ outPort (W:=fun l => Fin (r.privateVertices l)) r.site i)) + moment (r.station j) q (x ∘ outPort (W:=fun l => Fin (r.privateVertices l)) r.site j)=0
  rw [r.route_boundary,(path_parity (r.station i) (by simp) P).1,(path_parity (r.station j) (by simp) Q).1]
  simp only [Function.comp_apply,outPort]
  have zero (a b c : ZMod 2) : ((a+b)+(a+c))+(b+c)=0 := by
    calc _ = (a+a)+(b+b)+(c+c) := by ac_rfl
         _ = _ := by simp [ZModModule.add_self]
  exact zero ..

theorem TreeRow.pair_fiber_left {i j : Fin r.stationCount} (ne : i≠j)
    (p : Finset (Fin (r.privateEdges i))) (q : Finset (Fin (r.privateEdges j))) :
    fiber (r.pathPair p q) i=p := by
  ext a
  rw [mem_fiber]
  simp [TreeRow.pathPair,putEdge,Ne.symm ne]

theorem TreeRow.pair_fiber_right {i j : Fin r.stationCount} (ne : i≠j)
    (p : Finset (Fin (r.privateEdges i))) (q : Finset (Fin (r.privateEdges j))) :
    fiber (r.pathPair p q) j=q := by
  ext a
  rw [mem_fiber]
  simp [TreeRow.pathPair,putEdge,ne]

theorem TreeRow.pair_fiber_other {i j l : Fin r.stationCount} (ni : l≠i) (nj : l≠j)
    (p : Finset (Fin (r.privateEdges i))) (q : Finset (Fin (r.privateEdges j))) :
    fiber (r.pathPair p q) l=∅ := by
  ext a
  rw [mem_fiber]
  simp [TreeRow.pathPair,putEdge,ni.symm,nj.symm]

end
end DistinctCycleLengths.Stations
