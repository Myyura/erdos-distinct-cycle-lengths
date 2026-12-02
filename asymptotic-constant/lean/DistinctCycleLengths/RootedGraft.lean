module
public import DistinctCycleLengths.RootedNetworkBudget

/-! Attaching actual rooted decompositions below one skeleton node. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh
open scoped Classical

/-- The graph expanding one node before its positions in a larger tree are assigned. -/
structure NodeCore (parent : Network) {d : ℕ} (child : Fin d→Network) where
  n : ℕ
  graph : Edges d n
  left : Fin n
  right : Fin n
  distinct : left≠right
  shape : Shape graph left right
  expansion : EndpointIso (expand graph (fun i => (child i).graph)) parent.graph
  first : expansion.vertex (.inl left)=.inl false
  last : expansion.vertex (.inl right)=.inl true

variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {N : V→Network} {x : V}

def Frame.core (Z : Frame ρ N x) : NodeCore (N x) (fun i => N (Z.child i).val) :=
  ⟨Z.n,Z.graph,Z.left,Z.right,Z.distinct,Z.shape,Z.expansion,Z.first,Z.last⟩

def NodeCore.atNode {d : ℕ} {p : Network} {c : Fin d→Network} (Z : NodeCore p c)
    (whereChild : Fin d ≃ ↥(children ρ x)) (self : p=N x)
    (idc : ∀ i,c i=N (whereChild i).val) : Frame ρ N x := by
  subst p
  have eq : c=fun i => N (whereChild i).val := funext idc
  subst c
  exact ⟨d,Z.n,whereChild,Z.graph,Z.left,Z.right,Z.distinct,Z.shape,Z.expansion,Z.first,Z.last⟩

structure Realization (target : Network) where
  positions : Type
  [sizes : Fintype positions]
  [equality : DecidableEq positions]
  tree : Rooting positions
  diagram : RootedExpansion tree
  rootGraph : diagram.nets tree.root=target
attribute [instance] Realization.sizes Realization.equality

def Realization.leaf (p : Network) (one : p.edgeCount=1) : Realization p where
  positions := PUnit.{1}
  tree := ⟨.unit,fun _ => none,fun _ => by simp⟩
  diagram := {
    nets := fun _ => p
    view := fun _ => .edge one (by simp [children])
    depth := fun _ => 0
    descends := by simp }
  rootGraph := rfl

variable {d : ℕ} {c : Fin d → Network} {p : Network} (R : (i : Fin d) → Realization (c i))
namespace Graft
abbrev Pos := Option ((i : Fin d) × (R i).positions)

def put (i : Fin d) (z : (R i).positions) : Pos R := some ⟨i,z⟩

def tree : Rooting (Pos R) where
  root := none
  parent
    | none => none
    | some ⟨i,z⟩ => some (((R i).tree.parent z).map (Sigma.mk i))
  root_only := by rintro (_|⟨i,z⟩) <;> simp

def nets (p : Network) : Pos R → Network
  | none => p
  | some ⟨i,z⟩ => (R i).diagram.nets z

def depth : Pos R → ℕ
  | none => 0
  | some ⟨i,z⟩ => (R i).diagram.depth z+1

theorem deeper (a b : Pos R) (par : (tree R).parent b=some a) : depth R a<depth R b := by
  rcases b with _|⟨i,z⟩
  · contradiction
  obtain eq := Option.some.inj par
  cases parent : (R i).tree.parent z with
  | none =>
    have eq' : a=none := by simpa [parent] using eq.symm
    simp [eq',depth]
  | some y =>
    have eq' : a=put R i y := by simpa [parent,put] using eq.symm
    simpa [eq',put,depth] using (R i).diagram.descends y z parent

theorem at_root (a : Pos R) : a∈children (tree R) none ↔ ∃ i,a=put R i (R i).tree.root := by
  simp only [children,mem_filter,mem_univ,true_and]
  rcases a with _|⟨i,z⟩
  · simp [tree,put]
  · simp [tree,put,(R i).tree.root_only]

theorem at_child (i : Fin d) (x : (R i).positions) (a : Pos R) :
    a∈children (tree R) (put R i x) ↔ ∃ z,z ∈ children (R i).tree x ∧ a=put R i z := by
  simp only [children,mem_filter,mem_univ,true_and]
  rcases a with _|⟨j,z⟩
  · simp [tree,put]
  · by_cases same : j=i
    · subst j
      cases h : (R i).tree.parent z <;> simp [tree,put,h]
    · cases eq : (R j).tree.parent z <;> simp [tree,put,eq,same]

def rootChildren : Fin d ≃ ↥(children (tree R) none) := Equiv.ofBijective
  (fun i => ⟨put R i (R i).tree.root,(at_root R _).mpr ⟨i,rfl⟩⟩) ⟨by
    intro i j eq
    exact congrArg Sigma.fst (Option.some.inj (congrArg Subtype.val eq)), by
    intro a
    obtain ⟨i,h⟩ := (at_root R a.val).mp a.property
    exact ⟨i,Subtype.ext h.symm⟩⟩

def moreChildren (i : Fin d) (x : (R i).positions) :
    ↥(children (R i).tree x) ≃ ↥(children (tree R) (put R i x)) := Equiv.ofBijective
  (fun z => ⟨put R i z.val,(at_child R i x _).mpr ⟨z.val,z.property,rfl⟩⟩) ⟨by
    intro a b eq
    exact Subtype.ext (by simpa [put] using congrArg Subtype.val eq), by
    intro a
    obtain ⟨z,h,eq⟩ := (at_child R i x a.val).mp a.property
    exact ⟨⟨z,h⟩,Subtype.ext eq.symm⟩⟩

def lower (p : Network) (i : Fin d) (z : (R i).positions) : NodeView (tree R) (nets R p) (put R i z) := by
  cases (R i).diagram.view z with
  | edge one leaf =>
    apply NodeView.edge (ρ:=tree R) (N:=nets R p) (x:=put R i z) one
    apply eq_empty_iff_forall_notMem.mpr
    intro a h
    obtain ⟨_,hz,_⟩ := (at_child R i z a).mp h
    rw [leaf] at hz
    exact notMem_empty _ hz
  | internal Z =>
    apply NodeView.internal
    exact Z.core.atNode (Z.child.trans (moreChildren R i z)) rfl (fun _ => rfl)

end Graft

def Realization.graft (Z : NodeCore p c) : Realization p where
  positions := Graft.Pos R
  tree := Graft.tree R
  diagram := {
    nets := Graft.nets R p
    view := fun a => match a with
      | none => .internal (Z.atNode (Graft.rootChildren R) rfl (fun i => (R i).rootGraph.symm))
      | some ⟨i,z⟩ => Graft.lower R p i z
    depth := Graft.depth R
    descends := Graft.deeper R }
  rootGraph := rfl

end DistinctCycleLengths.NetworkBudget
end
