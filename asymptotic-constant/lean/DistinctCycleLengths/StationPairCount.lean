module
public import DistinctCycleLengths.StationPairCircuit

/-! Counting ordered choices of paths by their undirected cycle and orientation. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset MetricFamily Mesh Mesh.Subdivision Mesh.EarCount TwoTrees RigidApex
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

private theorem endpoints {i j l : Fin r.stationCount}
    {p : Finset (Fin (r.privateEdges i))} {q : Finset (Fin (r.privateEdges j))}
    (active : (fiber (r.pathPair p q) l).Nonempty) : l=i ∨ l=j := by
  by_contra! off
  exact active.ne_empty (r.pair_fiber_other off.1 off.2 p q)

private theorem pair_index {i j a b : Fin r.stationCount} (ij : i≠j) (ab : a≠b)
    {p : Finset (Fin (r.privateEdges i))} {q : Finset (Fin (r.privateEdges j))}
    {v : Finset (Fin (r.privateEdges a))} {w : Finset (Fin (r.privateEdges b))}
    (pn : p.Nonempty) (qn : q.Nonempty) (dir : decide (i<j)=decide (a<b))
    (eq : r.pathPair p q=r.pathPair v w) : i=a ∧ j=b := by
  have iPos : (fiber (r.pathPair v w) i).Nonempty := by rwa [←eq,r.pair_fiber_left ij]
  have jPos : (fiber (r.pathPair v w) j).Nonempty := by rwa [←eq,r.pair_fiber_right ij]
  have orient := decide_eq_decide.mp dir
  rcases endpoints r iPos with h|h <;> rcases endpoints r jPos with g|g <;> omega

theorem TreeRow.short_pairs {h : ℕ} (hp : 0<h) {x : Fin m→ℝ} (pos : ∀ e,0≤x e)
    (chosen : (i : Fin r.stationCount) → Finset (Finset (Fin (r.privateEdges i))))
    (allowed : ∀ i,chosen i ⊆ terminalPaths r.station i)
    (cost : ∀ i,(chosen i).Nonempty → (∑ e, x (r.edge (.inr ⟨i,e⟩))) ≤ h) :
    (∑ i, ∑ j, if r.mark h x i=r.mark h x j ∧ i≠j then (chosen i).card*(chosen j).card else 0)
      ≤ 2*((cycles G).filter (fun c => lengthOn c x ≤ 3*h)).card := by
  classical
  let pairs := (univ : Finset (Fin r.stationCount × Fin r.stationCount)).filter (fun z => r.mark h x z.1=r.mark h x z.2 ∧ z.1≠z.2)
  let D := pairs.sigma (fun z => chosen z.1 ×ˢ chosen z.2)
  let C := (cycles G).filter (fun c => lengthOn c x ≤ 3*h)
  let f (z : ↥D) : Bool × Finset (Fin m) := (decide (z.val.1.1<z.val.1.2),
    (r.pathPair z.val.2.1 z.val.2.2).map r.edge.toEmbedding)
  have code {z : ↥D} : f z ∈ (univ : Finset Bool) ×ˢ C := by
    obtain ⟨⟨⟨i,j⟩,p,q⟩,hz⟩ := z
    obtain ⟨pair,paths⟩ := mem_sigma.mp hz
    obtain ⟨same,ne⟩ := (mem_filter.mp pair).2
    obtain ⟨pi,qj⟩ := mem_product.mp paths
    have routeCost := r.same_interval pos hp same
    have pathCost (l : Fin r.stationCount) {v : Finset (Fin (r.privateEdges l))} (mem : v∈chosen l) :
        ∑ e ∈ v,x (r.edge (putEdge l e)) ≤ h :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pos _)).trans (cost l ⟨v,mem⟩)
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨(mem_cycles_iff ..).mpr (r.pair_cycle ne
      (mem_filter.mp (allowed i pi)).2 (mem_filter.mp (allowed j qj)).2),?_⟩⟩
    change lengthOn ((r.pathPair p q).map r.edge.toEmbedding) x ≤ _
    simp only [lengthOn,sum_map,Equiv.toEmbedding_apply]
    rw [r.sum_pair ne p q,r.route_length]
    linarith only [routeCost,pathCost i pi,pathCost j qj]
  have inj : Function.Injective f := by
    rintro ⟨⟨⟨i,j⟩,p,q⟩,hz⟩ ⟨⟨⟨a,b⟩,v,w⟩,hy⟩ eq
    obtain ⟨pair,paths⟩ := mem_sigma.mp hz
    obtain ⟨pair',_⟩ := mem_sigma.mp hy
    obtain ⟨pi,qj⟩ := mem_product.mp paths
    have ij := (mem_filter.mp pair).2.2
    have ab := (mem_filter.mp pair').2.2
    have exactSet := map_injective r.edge.toEmbedding (congrArg Prod.snd eq)
    have dir := congrArg Prod.fst eq
    obtain ⟨rfl,rfl⟩ := pair_index r ij ab (mem_filter.mp (allowed i pi)).2.1.1
      (mem_filter.mp (allowed j qj)).2.1.1 dir exactSet
    have eqP := congrArg (fun s => fiber s i) exactSet
    have eqQ := congrArg (fun s => fiber s j) exactSet
    simp only [r.pair_fiber_left ij] at eqP
    simp only [r.pair_fiber_right ij] at eqQ
    subst v
    subst w
    rfl
  have count := Fintype.card_le_of_injective (fun z : ↥D => (⟨f z,code⟩ : ↥((univ : Finset Bool) ×ˢ C)))
    (fun _ _ eq => inj (congrArg Subtype.val eq))
  simp only [Fintype.card_coe,card_product,card_univ,Fintype.card_bool] at count
  simpa only [D,pairs,card_sigma,card_product,sum_filter,Fintype.sum_prod_type] using count

end
end DistinctCycleLengths.Stations
