module
public import DistinctCycleLengths.StationFamilies
public import DistinctCycleLengths.RootedNetworkPaths
public import DistinctCycleLengths.MetricSpanningTrees

/-! Relabelling an arbitrary finite tree with private two-terminal networks.
The model retains an endpoint-preserving isomorphism for each individual station. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees Mesh Mesh.Subdivision RigidApex Stations
open scoped Classical
variable {A V I : Type*} {B W : I → Type*}
variable (tree : A → V×V) (site : I→V)
variable (N : (i : I) → B i → External (W i) × External (W i))

structure LabelledTree where
  m : ℕ
  n : ℕ
  graph : Edges m n
  row : TreeRow graph
  iso : EndpointIso (collapsed tree site N) graph
  index : Fin row.stationCount ≃ I
  networkIso : ∀ j,EndpointIso (N (index j)) (row.station j)
  terminals : ∀ j (b : Bool),(networkIso j).vertex (.inl b) = .inl b

variable [Fintype A] [Fintype V] [Fintype I] [∀i,Fintype (B i)] [∀i,Fintype (W i)]

/-- One may use any finite sets for the tree, station indices, and private labels. -/
def labelled_tree_row (ct : Whole tree) (size : Fintype.card A+1=Fintype.card V)
    (cn : ∀i,Whole (N i)) : LabelledTree tree site N := by
  classical
  let a := Fintype.equivFin A
  let v := Fintype.equivFin V
  let idx := (Fintype.equivFin I).symm
  let b (j : Fin (Fintype.card I)) := Fintype.equivFin (B (idx j))
  let w (j : Fin (Fintype.card I)) := Fintype.equivFin (W (idx j))
  let t := labelled a v tree
  let s (j) := v (site (idx j))
  let u (j) := Equiv.sumCongr (Equiv.refl Bool) (w j)
  let net (j) (e : Fin (Fintype.card (B (idx j)))) := onEnds (u j) (N (idx j) ((b j).symm e))
  let ext (j) : EndpointIso (N (idx j)) (net j) :=
    ⟨b j,u j,fun e => by simp [net]⟩
  let T : EndpointIso tree t := ⟨a,v,fun e => (labelled_apply a v tree e).symm⟩
  have con := T.whole ct
  have forest : Forest t := forest_of_independent t (MetricTrees.tree_independent t
    ((MetricTrees.mem_trees t).mpr ⟨by simpa [MetricTrees.spans,Whole] using con,by simpa using size⟩))
  let privateB := (Equiv.sigmaCongrRight (fun j => (b j).symm)).trans (Equiv.sigmaCongrLeft idx)
  let privateW := (Equiv.sigmaCongrRight (fun j => (w j).symm)).trans (Equiv.sigmaCongrLeft idx)
  let eb := Equiv.sumCongr a.symm privateB
  let vw := Equiv.sumCongr v.symm.optionCongr privateW
  let C := collapsed tree site N
  let e0 := Fintype.equivFin (OutE A B)
  let v0 := Fintype.equivFin (OutV V W)
  let G := labelled e0 v0 C
  let iso : EndpointIso C G := ⟨e0,v0,fun e => (labelled_apply e0 v0 C e).symm⟩
  have somev (x : V) : v.optionCongr.symm (some (v x))=some x := congrArg some (v.symm_apply_apply x)
  have port (j) (z : External (W (idx j))) : vw (outPort s j (u j z)) = outPort site (idx j) z := by
    rcases z with (_|_)|z <;> simp [s,u,outPort,vw,privateW,somev]
  have transport (e) : onEnds vw (collapsed t s net e) = C (eb e) := by
    rcases e with e|⟨j,e⟩
    · simp [C,collapsed,eb,vw,t,labelled,onEnds,somev]
    · exact Prod.ext (port j (N (idx j) ((b j).symm e)).1)
        (port j (N (idx j) ((b j).symm e)).2)
  let row : TreeRow G := {
    treeEdges := Fintype.card A
    treeVertices := Fintype.card V
    stationCount := Fintype.card I
    privateEdges := fun j => Fintype.card (B (idx j))
    privateVertices := fun j => Fintype.card (W (idx j))
    tree := t
    site := s
    station := net
    root := con.1.choose
    connected := con
    forest := forest
    treeSize := size
    networkConnected := fun j => (ext j).whole (cn (idx j))
    edge := eb.trans e0
    vertex := vw.trans v0
    incidence := fun e => by
      rw [Equiv.trans_apply,←iso.incidence,←transport]
      rfl }
  exact ⟨_,_,G,row,iso,idx,ext,fun _ _ => rfl⟩

variable {tree site N}
omit [Fintype A] [Fintype V] [Fintype I] [∀i,Fintype (W i)] in
theorem LabelledTree.path_count (l : LabelledTree tree site N) (j) :
    (terminalPaths l.row.station j).card=(terminalPaths N (l.index j)).card := by
  classical
  let e := l.networkIso j
  have f := NetworkBudget.path_iso_le e (.inl false) (.inl true)
  have b := NetworkBudget.path_iso_le e.symm (.inl false) (.inl true)
  have fw (c : Bool) : e.vertex (.inl c) = .inl c := l.terminals j c
  have bw (c : Bool) : e.symm.vertex (.inl c) = .inl c := e.vertex.symm_apply_eq.mpr (fw c).symm
  rw [fw,fw] at f
  rw [bw,bw] at b
  exact le_antisymm b f

omit [Fintype A] [Fintype V] [Fintype I] in
theorem LabelledTree.station_rank (l : LabelledTree tree site N) (j) :
    l.row.stationRank j = Fintype.card (B (l.index j))+1-Fintype.card (External (W (l.index j))) := by
  have b := Fintype.card_congr (l.networkIso j).edge
  have w := Fintype.card_congr (l.networkIso j).vertex
  simp [External] at b w ⊢
  unfold TreeRow.stationRank
  omega

end DistinctCycleLengths.Structure
