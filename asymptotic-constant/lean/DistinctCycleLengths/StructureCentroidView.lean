module
public import DistinctCycleLengths.StructureOrientedSplit
public import DistinctCycleLengths.MeshChordGraph

/-! A centroid expansion of an actual block. Repeatedly fold the lighter
side of a proper two-separation into one network. Its rank is at most
half the original rank minus one half, and skeleton order decreases. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {m n : ℕ} {G : Edges m n}

structure CentroidView (G : Edges m n) where
  edges : Type
  verts : Type
  [edgeFin : Fintype edges]
  [vertFin : Fintype verts]
  graph : edges → verts × verts
  B : edges → Type
  W : edges → Type
  [edgeFibFin : ∀ i,Fintype (B i)]
  [vertFibFin : ∀ i,Fintype (W i)]
  net : (i : edges) → B i → External (W i) × External (W i)
  output : EndpointIso (expand graph net) G
  bico : BiconnectedOn graph univ univ
  noloop : ∀ i,(graph i).1 ≠ (graph i).2
  netWhole : ∀ i,Whole (net i)
  netBico : ∀ i,BiconnectedOn (markedClosure (net i) (.inl false) (.inl true)) univ univ
  netNonloop : ∀ i e,(net i e).1 ≠ (net i e).2
  balanced : ∀ i,2*labelledRank (net i) ≤ labelledRank G-1

attribute [instance] CentroidView.edgeFin CentroidView.vertFin
  CentroidView.edgeFibFin CentroidView.vertFibFin

theorem port_injective {I X : Type*} {W : I → Type*} (g : I → X × X) (i : I)
    (nl : (g i).1 ≠ (g i).2) : Function.Injective (port (W := W) g i) := by
  rintro (a|z) (b|w) eq
  · cases a <;> cases b <;> simp_all [port]
  · cases a <;> contradiction
  · cases b <;> contradiction
  · exact congrArg Sum.inr (by simpa [port] using eq)

namespace CentroidView
variable (C : CentroidView G)

def fold (D : TwoSplit C.graph)
    (h : 2*D.sideRank C.net ≤ labelledRank (expand C.graph C.net)-1) : CentroidView G where
  edges := Option ↥D.left.edges
  verts := ↥D.left.verts
  graph := D.leftEnds
  B := D.foldedB (B := C.B)
  W := D.foldedW (W := C.W)
  net := D.folded C.net
  output := (D.foldedIso C.net).trans C.output
  bico := (D.children C.bico).1
  noloop := D.skeleton_loopless C.noloop
  netWhole i := composed_whole D.networks (fun j => C.net (D.asExpansion.edge j)) _
    (D.network_whole C.bico i) (fun b => C.netWhole _)
  netBico i := composed_closed D.networks (fun j => C.net (D.asExpansion.edge j)) _
    (D.fiber_loopless C.noloop i) (D.network_whole C.bico i) (D.network_closed C.bico i)
    (fun _ => C.netWhole _) (fun _ => C.netBico _)
  netNonloop := by
    rintro i ⟨b,e⟩ eq
    apply C.netNonloop (D.asExpansion.edge ⟨i,b⟩) e
    apply port_injective (D.networks i) b (D.fiber_loopless C.noloop i b)
    exact (innerVertex i).injective eq
  balanced := by
    rintro (_|i)
    · rw [D.folded_none_rank,C.output.rank_eq] at *
      exact h
    · rw [D.folded_some_rank]
      exact C.balanced i.val

include C in
theorem reduce : ∃ C' : CentroidView G, Fintype.card C'.verts ≤ 3 ∨ VertexConnectivity (underlying C'.graph) 3 := by
  classical
  suffices H : ∀ k : ℕ, ∀ (C : CentroidView G), Fintype.card C.verts=k →
      ∃ C' : CentroidView G, Fintype.card C'.verts ≤ 3 ∨ VertexConnectivity (underlying C'.graph) 3 by
    exact H _ C rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro C hk
    by_cases small : Fintype.card C.verts ≤ 3
    · exact ⟨C,Or.inl small⟩
    rcases split_or_rigid C.bico (by omega) with splits|rigid
    · obtain ⟨D⟩ := splits
      obtain ⟨Q,less,half⟩ := D.orient_lighter C.net
      exact ih _ (hk ▸ less) (C.fold Q half) rfl
    · exact ⟨C,Or.inr rigid⟩

end CentroidView
end DistinctCycleLengths.Structure
