module
public import DistinctCycleLengths.RootedNetworkModel

/-! Lemma 4.4 for graph-labelled rooted decompositions. All ranks, path
counts and the disjointness tests come from finite graphs. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset Mesh Mesh.Subdivision Structure RigidApex TwoTrees
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {N : V→Network} {x : V}

namespace Frame
variable (Z : Frame ρ N x)
theorem parallel_paths (poles : ∀ i,SameEnds (Z.graph i) (Z.left,Z.right)) :
    (∑ i∈children ρ x,((N i).excess+1)) ≤ (N x).excess+1 := by
  rw [←Z.sum_children]
  simp only [Network.excess_eq]
  exact (paths_parallel Z.graph (fun i => (Z.next i).graph) Z.left Z.right Z.distinct poles).trans Z.local_paths

theorem series_paths (path : PathSet Z.graph Z.left Z.right univ) :
    (∏ i∈children ρ x,(1+(N i).excess)) ≤ (N x).excess+1 := by
  rw [←Z.product_children]
  simp only [Nat.add_comm 1,Network.excess_eq]
  exact (paths_series Z.graph (fun i => (Z.next i).graph) Z.left Z.right path).trans Z.local_paths

variable (D : MarkedRigid Z.graph Z.left Z.right)
def indexOf (f : Fin Z.d → ℕ) (i : V) : ℕ := if h : i∈children ρ x then f (Z.child.symm ⟨i,h⟩) else 0

def pairNumber (i : V) := Z.indexOf (fun j => (cyclePairs (ends D.F.graph) D.mark (D.child j)).card) i
def disjointChild (i : V) : Prop := ∃ j : Fin Z.d, (Z.child j).val=i ∧ disjointEdges D.F.graph D.mark (D.child j)

theorem pair_at (j : Fin Z.d) : Z.pairNumber D (Z.child j).val = (cyclePairs (ends D.F.graph) D.mark (D.child j)).card := by
  simp [pairNumber,indexOf,(Z.child j).property]

theorem rigid_paths :
    (markedCycles D.F.graph D.mark).card+(∑ i∈children ρ x, Z.pairNumber D i*(N i).excess) ≤ (N x).excess+1 := by
  rw [←Z.sum_children]
  simp only [Z.pair_at,Network.excess_eq]
  exact (D.count_expanded (fun i => (Z.next i).graph) Z.distinct (fun i => (Z.next i).excess)
    (fun i => (Z.next i).excess_eq.le)).trans Z.local_paths

theorem rigid_common (H : DeletionInputs) {i : V} (hi : i∈children ρ x) : 2≤Z.pairNumber D i := by
  let j := Z.child.symm ⟨i,hi⟩
  have eq : (Z.child j).val=i := congrArg Subtype.val (Z.child.apply_symm_apply ⟨i,hi⟩)
  rw [←eq,Z.pair_at]
  exact D.pair_two H (D.parent_ne_child j)

theorem rigid_disjoint (H : DeletionInputs) {i : V} (sep : Z.disjointChild D i) :
    sizeRank D.F.graph-1 ≤ Z.pairNumber D i := by
  obtain ⟨j,rfl,dis⟩ := sep
  rw [Z.pair_at]
  exact H.disjoint _ _ _ dis
end Frame

/-- Computed local data, with the rigid parameters read from the edge-labelled graph. -/
structure NodeStats (V : Type) where
  kind : Kind
  s : ℕ := 0
  a : ℕ := 0
  t : ℕ := 0
  pair : V→ℕ := fun _ => 0
  disj : V→Prop := fun _ => False

def Frame.stats (Z : Frame ρ N x) : NodeStats V := match Z.shape with
  | .series _ => {kind:=.series}
  | .parallel _ => {kind:=.parallel}
  | .rigid D => ⟨.rigid, sizeRank D.F.graph, apexNumber D.F.graph, (markedCycles D.F.graph D.mark).card, Z.pairNumber D, Z.disjointChild D⟩

def NodeView.stats : NodeView ρ N x → NodeStats V
  | .edge _ _ => {kind:=.edge}
  | .internal Z => Z.stats

variable (Q : RootedExpansion ρ)

private theorem get_series {x : V} (kind : (Q.view x).stats.kind=.series) :
    ∃ Z : Frame ρ Q.nets x, PathSet Z.graph Z.left Z.right univ := by
  cases hv : Q.view x with
  | edge => simp [hv,NodeView.stats] at kind
  | internal Z =>
    cases hh : Z.shape with
    | parallel => simp [hv,NodeView.stats,Frame.stats,hh] at kind
    | rigid => simp [hv,NodeView.stats,Frame.stats,hh] at kind
    | series path => exact ⟨Z,path⟩

private theorem get_rigid {x : V} (kind : (Q.view x).stats.kind=.rigid) :
    ∃ Z : Frame ρ Q.nets x, ∃ D : MarkedRigid Z.graph Z.left Z.right,
      (Q.view x).stats = ⟨.rigid, sizeRank D.F.graph, apexNumber D.F.graph, (markedCycles D.F.graph D.mark).card, Z.pairNumber D, Z.disjointChild D⟩ := by
  cases hv : Q.view x with
  | edge => simp [hv,NodeView.stats] at kind
  | internal Z =>
    cases hh : Z.shape with
    | parallel => simp [hv,NodeView.stats,Frame.stats,hh] at kind
    | series => simp [hv,NodeView.stats,Frame.stats,hh] at kind
    | rigid D => exact ⟨Z,D,by simp [NodeView.stats,Frame.stats,hh]⟩

def RootedExpansion.data (Q : RootedExpansion ρ) : Data ρ where
  kind x := (Q.view x).stats.kind
  w x := (Q.nets x).excess
  b x := (Q.nets x).rank
  s x := (Q.view x).stats.s
  a x := (Q.view x).stats.a
  t x := (Q.view x).stats.t
  pair x := (Q.view x).stats.pair
  disj x := (Q.view x).stats.disj
  child_rank x := by have := (Q.nets x).rank_lt_paths; unfold Network.excess; omega
  leaf x hx := by
    cases h : Q.view x with
    | edge _ e => exact e
    | internal Z => cases hh : Z.shape <;> simp [h,NodeView.stats,Frame.stats,hh] at hx
  parallel x hx := by
    cases h : Q.view x with
    | edge => simp [h,NodeView.stats] at hx
    | internal Z =>
      cases hh : Z.shape with
      | parallel ends => exact Z.parallel_paths ends
      | series => simp [h,NodeView.stats,Frame.stats,hh] at hx
      | rigid => simp [h,NodeView.stats,Frame.stats,hh] at hx
  series x hx := by obtain ⟨Z,path⟩ := get_series Q hx; exact Z.series_paths path
  series_rank x hx := by obtain ⟨Z,path⟩ := get_series Q hx; exact Z.series_rank path
  rigid_rank x hx := by obtain ⟨Z,D,eq⟩ := get_rigid Q hx; rw [eq]; exact Z.rigid_rank D
  rigid_paths x hx := by obtain ⟨Z,D,eq⟩ := get_rigid Q hx; rw [eq]; exact Z.rigid_paths D

theorem RootedExpansion.estimates (H : DeletionInputs) : RigidEstimates ρ Q.data 4000 := by
  constructor
  · intro x hx; obtain ⟨Z,D,eq⟩ := get_rigid Q hx
    simpa [RootedExpansion.data,eq] using D.apex_positive
  · intro x hx; obtain ⟨Z,D,eq⟩ := get_rigid Q hx
    simpa [RootedExpansion.data,eq] using (rigid_count H D.F).2.1 D.mark
  · intro x hx; obtain ⟨Z,D,eq⟩ := get_rigid Q hx
    simpa [RootedExpansion.data,eq] using D.marked_two H
  · intro x hx i hi; obtain ⟨Z,D,eq⟩ := get_rigid Q hx
    simpa [RootedExpansion.data,eq] using Z.rigid_common D H hi
  · intro x hx i _ dis; obtain ⟨Z,D,eq⟩ := get_rigid Q hx
    change (Q.view x).stats.disj i at dis
    rw [eq] at dis
    simpa [RootedExpansion.data,eq] using Z.rigid_disjoint D H dis

theorem rooted_path_budget (H : DeletionInputs) :
    (∑ x : V with charged ρ Q.data x,(Q.nets x).rank) ≤ 8002*((Q.nets ρ.root).paths-1) ∧
    (∑ x : V with (Q.view x).stats.kind=.rigid,(Q.view x).stats.a*(Q.view x).stats.s) ≤ 8000*((Q.nets ρ.root).paths-1) ∧
    (∑ x : V with (Q.view x).stats.kind=.rigid, ∑ i∈(children ρ x).filter ((Q.view x).stats.disj),
      ((Q.view x).stats.s-2)*(Q.nets i).excess) ≤ (Q.nets ρ.root).paths-1 :=
  terminal_path_budgets ρ Q.data (Q.estimates H)

end DistinctCycleLengths.NetworkBudget
end
