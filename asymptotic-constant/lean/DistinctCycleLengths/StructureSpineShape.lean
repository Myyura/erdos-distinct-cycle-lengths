module
public import DistinctCycleLengths.StructureLoneStation
public import DistinctCycleLengths.StructureOpenTransfer
public import DistinctCycleLengths.RootedPorts

/-! A rooted tree of whole private stations, indexed by real nodes of
the input decomposition. Parallel gluing identifies the roots of the spines. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees Mesh Mesh.Subdivision RigidApex Stations NetworkBudget
open scoped Classical
variable {P : Type} (N : P→Network)

structure StationSpine where
  A : Type
  V : Type
  I : Type
  [edgeCount : Fintype A]
  [vertexCount : Fintype V]
  [siteCount : Fintype I]
  tree : A→V×V
  root : V
  site : I→V
  owner : I→P
  connected : Whole tree
  size : Fintype.card A+1=Fintype.card V
attribute [instance] StationSpine.edgeCount StationSpine.vertexCount StationSpine.siteCount

namespace StationSpine
variable (S : StationSpine (P:=P))
def station (i : S.I) := (N (S.owner i)).graph
def graph := collapsed S.tree S.site (S.station N)

def labels := labelled_tree_row S.tree S.site (S.station N) S.connected S.size (fun i => (N (S.owner i)).connected)

def initial (a : P) : StationSpine (P:=P) where
  A := PEmpty
  V := Unit
  I := Unit
  tree := pointTree
  root := ()
  site _ := ()
  owner _ := a
  connected := point_whole
  size := by simp

def hole : StationSpine (P:=P) where
  A := PEmpty
  V := Unit
  I := PEmpty
  tree := pointTree
  root := ()
  site _ := ()
  owner i := nomatch i
  connected := point_whole
  size := by simp

variable {J : Type} [Fintype J] (S : J→StationSpine (P:=P))
abbrev BranchVertex := Option ((i : J) × {v : (S i).V // v≠(S i).root})
def putVertex (i : J) (v : (S i).V) : BranchVertex S :=
  if h : v=(S i).root then none else some ⟨i,⟨v,h⟩⟩

def wedge : StationSpine (P:=P) where
  A := (i : J) × (S i).A
  V := BranchVertex S
  I := (i : J) × (S i).I
  tree e := onEnds (putVertex S e.1) ((S e.1).tree e.2)
  root := none
  site z := putVertex S z.1 ((S z.1).site z.2)
  owner z := (S z.1).owner z.2
  connected := by
    refine ⟨⟨none,trivial⟩,?_⟩
    intro c agree
    have anchor : ∀ z : BranchVertex S,c z=c none := by
      rintro (_|⟨i,⟨v,hv⟩⟩)
      · rfl
      · have h := (S i).connected.2 (c ∘ putVertex S i)
          (fun e _ _ _ => agree ⟨i,e⟩ trivial trivial trivial) v trivial (S i).root trivial
        simpa [putVertex,hv] using h
    exact fun x _ y _ => (anchor x).trans (anchor y).symm
  size := by
    have per (i) : Fintype.card ((S i).A)=Fintype.card {v : (S i).V // v≠(S i).root} := by
      have size := (S i).size
      rw [Fintype.card_subtype_compl]
      simp
      omega
    simp [BranchVertex,Fintype.card_sigma,per]

/-- Extend the spine by one branch at the root. The source edge group can
contain segments on both sides of the active child in a series composition. -/
def extend (S : StationSpine (P:=P)) : StationSpine (P:=P) where
  A := Option S.A
  V := Option S.V
  I := S.I
  tree
    | none => (none,some S.root)
    | some e => onEnds some (S.tree e)
  root := none
  site i := some (S.site i)
  owner := S.owner
  connected := by
    refine ⟨⟨none,trivial⟩,?_⟩
    intro c agree
    have anchor (x) : c x=c none := by
      cases x with
      | none => rfl
      | some v =>
        have spine := S.connected.2 (c ∘ some) (fun e _ _ _ => agree (some e) trivial trivial trivial) v trivial S.root trivial
        exact spine.trans (agree none trivial trivial trivial).symm
    exact fun x _ y _ => (anchor x).trans (anchor y).symm
  size := by simp [S.size]

end StationSpine
end DistinctCycleLengths.Structure
