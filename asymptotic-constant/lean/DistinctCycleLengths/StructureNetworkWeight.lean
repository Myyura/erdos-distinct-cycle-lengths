module
public import DistinctCycleLengths.StructureNetworkCut
public import DistinctCycleLengths.MetricSpanningTrees

/-! A global spanning tree uses at least as many edges in each child
network as that child has private vertices. Thus its chord weight at
that skeleton edge is at most the child's rank plus one. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.Subdivision MetricTrees TwoTrees RigidApex
open scoped Classical
variable {A U : Type*} [Fintype A] [Fintype U]

theorem whole_edge_budget (g : A → U × U) (conn : Whole g) : Fintype.card U ≤ Fintype.card A+1 := by
  classical
  let i := Fintype.equivFin A
  let j := Fintype.equivFin U
  let G := labelled i j g
  have spansG : spans G univ := by
    have h : connectedOn G univ univ = true := (cut_relabel i j g univ).mpr (by simpa [Whole] using conn)
    simpa [spans] using (cut_iff_vertex G univ).mp h
  obtain ⟨S,hS,inc⟩ := exists_tree_subset G spansG
  have size := ((mem_trees G).mp hS).2
  have all := card_le_card inc
  simp only [card_univ,Fintype.card_fin] at all
  omega

variable {I X : Type*} {B W : I → Type*}
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))
variable (selected : Private B → Prop)
def collapsePorts {Z : Type*} : External Z → Option Z
  | .inl _ => none
  | .inr z => some z

theorem selected_network_connected (global : VertexConnected (expand g N) (fun _ => True) selected) (i : I) :
    Whole (fun e : {b : B i // selected ⟨i,b⟩} => onEnds collapsePorts (N i e.val)) := by
  classical
  refine ⟨⟨none,trivial⟩,?_⟩
  intro c align
  let color : X ⊕ Private W → Bool
    | .inl _ => c none
    | .inr ⟨j,w⟩ => if h : j=i then c (some (h ▸ w)) else c none
  have port_eq (w : External (W i)) : color (port g i w) = c (collapsePorts w) := by
    rcases w with b|w
    · cases b <;> rfl
    · simp [port,color,collapsePorts]
  have rest {j : I} (ne : j ≠ i) (w : External (W j)) : color (port g j w) = c none := by
    rcases w with b|w
    · cases b <;> rfl
    · simp [port,color,ne]
  have eq (a : Private B) (ha : selected a) :
      color ((expand g N a).1) = color ((expand g N a).2) := by
    rcases a with ⟨j,e⟩
    by_cases same : j=i
    · subst j
      exact (port_eq _).trans ((align ⟨e,ha⟩ trivial trivial trivial).trans (port_eq _).symm)
    · exact (rest same _).trans (rest same _).symm
  have image (z : Option (W i)) : ∃ x : X ⊕ Private W,color x=c z := by
    cases z with
    | none => exact ⟨.inl (g i).1,rfl⟩
    | some w => exact ⟨.inr ⟨i,w⟩,by simp [color]⟩
  intro u _ v _
  obtain ⟨x,hx⟩ := image u
  obtain ⟨y,hy⟩ := image v
  exact hx.symm.trans ((global.2 color (fun a ha _ _ => eq a ha) x trivial y trivial).trans hy)

variable [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]

theorem network_chord_bound (global : VertexConnected (expand g N) (fun _ => True) selected) (i : I) :
    ((univ : Finset (B i)).filter (fun e => ¬selected ⟨i,e⟩)).card ≤
      (Fintype.card (B i)+1 - Fintype.card (External (W i)))+1 := by
  classical
  have b := whole_edge_budget _ (selected_network_connected g N selected global i)
  rw [Fintype.card_option,Fintype.card_subtype] at b
  have split := card_filter_add_card_filter_not (s := (univ : Finset (B i))) (p := fun e => selected ⟨i,e⟩)
  simp only [card_univ] at split
  simp only [External,Fintype.card_sum,Fintype.card_bool]
  omega

end DistinctCycleLengths.Structure
