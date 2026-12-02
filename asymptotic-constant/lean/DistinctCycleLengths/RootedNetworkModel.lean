module
public import DistinctCycleLengths.StructureNetworkWeight
public import DistinctCycleLengths.RootedRigidMark
public import DistinctCycleLengths.RootedNetworkPaths
public import DistinctCycleLengths.NetworkPathBudget

/-! The graph data of a rooted SPQR tree. At an internal node the edge
and vertex bijections identify its graph with the expansion by its
actual children. The designated parent edge is absent from the expansion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset Mesh Mesh.Subdivision Mesh.EarCount Structure RigidApex TwoTrees
open scoped Classical

structure Network where
  edgeCount : ℕ
  insideCount : ℕ
  graph : Fin edgeCount → External (Fin insideCount) × External (Fin insideCount)
  connected : Whole graph
  loopless : ∀ e,(graph e).1≠(graph e).2
  closed : BiconnectedOn (markedClosure graph (.inl false) (.inl true)) univ univ

namespace Network
def rank (N : Network) := N.edgeCount+1-(N.insideCount+2)
def paths (N : Network) := (allPaths N.graph (.inl false) (.inl true)).card
def excess (N : Network) := N.paths-1

theorem rank_lt_paths (N : Network) : N.rank+1≤N.paths := by
  have h := network_terminal_count N.graph (u:=.inl false) (v:=.inl true) (by simp) N.connected N.loopless N.closed
  simpa [rank,paths,External,add_comm] using h

theorem excess_eq (N : Network) : N.excess+1=N.paths := by
  have := N.rank_lt_paths
  unfold excess
  omega

theorem rank_cast (N : Network) : (N.rank:ℤ)=labelledRank N.graph := by
  have h := whole_edge_budget N.graph N.connected
  simp only [Fintype.card_fin,External,Fintype.card_sum,Fintype.card_bool] at h
  simp only [rank,labelledRank,External,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  omega
end Network

inductive Shape {d n : ℕ} (g : Edges d n) (u v : Fin n) : Type where
  | parallel (ends : ∀ i,SameEnds (g i) (u,v))
  | series (entirePath : PathSet g u v univ)
  | rigid (marked : MarkedRigid g u v)

variable {V : Type} [Fintype V] [DecidableEq V] (ρ : Rooting V) (N : V → Network) (x : V)

structure Frame where
  d : ℕ
  n : ℕ
  child : Fin d ≃ ↥(children ρ x)
  graph : Edges d n
  left : Fin n
  right : Fin n
  distinct : left≠right
  shape : Shape graph left right
  expansion : EndpointIso (expand graph (fun i => (N (child i).val).graph)) (N x).graph
  first : expansion.vertex (.inl left)=.inl false
  last : expansion.vertex (.inl right)=.inl true

inductive NodeView where
  | edge (realEdge : (N x).edgeCount=1) (leaf : children ρ x=∅)
  | internal (frame : Frame ρ N x)

structure RootedExpansion where
  nets : V → Network
  view : ∀ x,NodeView ρ nets x
  depth : V → ℕ
  descends : ∀ x y,ρ.parent y=some x → depth x<depth y

variable {ρ N x} (Z : Frame ρ N x)
namespace Frame

def next (i : Fin Z.d) := N (Z.child i).val

theorem sum_children {A : Type*} [AddCommMonoid A] (f : V→A) :
    (∑ i,f (Z.child i).val) = ∑ i∈children ρ x,f i :=
  (Z.child.sum_comp (fun j => f j.val)).trans (sum_coe_sort _ f)

theorem product_children (f : V→ℕ) :
    (∏ i,f (Z.child i).val) = ∏ i∈children ρ x,f i :=
  (Z.child.prod_comp (fun j => f j.val)).trans (prod_coe_sort _ f)

theorem local_paths : (allPaths (expand Z.graph (fun i => (Z.next i).graph)) (.inl Z.left) (.inl Z.right)).card ≤
    (N x).paths := by
  have bound := path_iso_le Z.expansion (.inl Z.left) (.inl Z.right)
  rw [Z.first,Z.last] at bound
  convert bound using 1
  · unfold Frame.next
    congr 1
  · unfold Network.paths
    congr 1

theorem euler : ((N x).rank:ℤ)=labelledRank Z.graph+∑ i∈children ρ x,((N i).rank:ℤ) := by
  rw [←Z.sum_children]
  simp only [Network.rank_cast]
  exact Z.expansion.rank_eq.symm.trans (rank_expansion ..)

theorem series_rank (path : PathSet Z.graph Z.left Z.right univ) :
    (N x).rank ≤ ∑ i∈children ρ x,(N i).rank := by
  have ind := (Stations.path_parity Z.graph Z.distinct path).2
  have bound := independent_card (G:=Z.graph) (A:=univ) (U:=univ) (subset_univ _) (mem_univ Z.left)
    (fun s sub even => ind s sub (circulation_iff.mpr even))
  have card := Z.left.isLt
  simp only [card_univ,Fintype.card_fin] at bound
  have le : labelledRank Z.graph ≤ 0 := by simp [labelledRank]; omega
  have h := Z.euler
  exact_mod_cast (show ((N x).rank:ℤ) ≤ ∑ i∈children ρ x,((N i).rank:ℤ) by linarith)

theorem rigid_rank (D : MarkedRigid Z.graph Z.left Z.right) :
    (N x).rank+1 ≤ sizeRank D.F.graph + ∑ i∈children ρ x,(N i).rank := by
  have a := Z.euler
  have rank := D.rank_eq
  have max := max_degree_data D.F.graph D.F.rigid
  have h : (sizeRank D.F.graph:ℤ) = labelledRank Z.graph+1 := by
    simp only [labelledRank,Fintype.card_fin]
    omega
  exact_mod_cast (show ((N x).rank:ℤ)+1 ≤ (sizeRank D.F.graph:ℤ)+∑ i∈children ρ x,((N i).rank:ℤ) by linarith)

end Frame
end DistinctCycleLengths.NetworkBudget
end
