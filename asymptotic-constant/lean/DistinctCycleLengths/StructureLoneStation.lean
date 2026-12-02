module
public import DistinctCycleLengths.StructureParallelOutput

/-! Keeping a single child network as an independent component is an
embedded tree with one base vertex and one station. Its edge labels form
exactly its own fibre of the original expansion. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees RigidApex Mesh Mesh.Subdivision Stations
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {B W : I→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
variable (g : I→X×X) (N : (i:I)→B i→External (W i)×External (W i))
variable {m n : ℕ} {G : Edges m n} (iso : EndpointIso (expand g N) G)
    (wn : ∀i,Whole (N i)) (nl : ∀i,(g i).1≠(g i).2)
    (nn : ∀i e,(N i e).1≠(N i e).2) (bc : ∀i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)

def loneIso (i : I) : EndpointIso (collapsed pointTree (fun _ : Unit => ()) (fun _ => N i)) (N i) where
  edge := {
    toFun := fun | .inl e => nomatch e | .inr a => a.2
    invFun := fun e => .inr ⟨(),e⟩
    left_inv := by rintro (e|⟨⟨⟩,e⟩); exact nomatch e; rfl
    right_inv := fun _ => rfl }
  vertex := {
    toFun := fun | .inl none => .inl true | .inl (some _) => .inl false | .inr t => .inr t.2
    invFun := fun | .inl false => .inl (some ()) | .inl true => .inl none | .inr w => .inr ⟨(),w⟩
    left_inv := by rintro ((_ | ⟨⟩) | ⟨⟨⟩,w⟩) <;> rfl
    right_inv := by rintro ((_ | _) | w) <;> rfl }
  incidence := by
    let v : OutV Unit (fun _ : Unit => W i) → External (W i) := fun
      | .inl none => .inl true | .inl (some _) => .inl false | .inr t => .inr t.2
    have toPort (z : External (W i)) : v (outPort (fun _ : Unit => ()) () z)=z := by
      rcases z with (_|_)|w <;> rfl
    rintro (e|⟨⟨⟩,e⟩)
    · exact nomatch e
    · exact Prod.ext (toPort (N i e).1) (toPort (N i e).2)

def loneLabels (i : I) := labelled_tree_row pointTree (fun _ : Unit => ()) (fun _ => N i)
  point_whole (by simp) (fun _ => wn i)

def loneTree (i : I) : EmbeddedTree G := by
  let e := (loneIso N i).edge.toEmbedding.trans (⟨Sigma.mk i,fun _ _ eq => by simpa using eq⟩ : B i ↪ Private B)
  let v := (loneIso N i).vertex.toEmbedding.trans (⟨port g i,port_injective g i (nl i)⟩ : External (W i) ↪ X ⊕ Private W)
  have ends (z) : SameEnds (onEnds (v.trans iso.vertex.toEmbedding) (collapsed pointTree (fun _ : Unit => ()) (fun _ => N i) z))
      (G ((e.trans iso.edge.toEmbedding) z)) := by
    apply Or.inl
    apply Eq.trans _ (iso.incidence (e z))
    have h := (loneIso N i).incidence z
    exact congrArg (onEnds iso.vertex ∘ onEnds (port g i)) h
  exact (loneLabels N wn i).embed ((loneIso N i).symm.whole (wn i))
    (e.trans iso.edge.toEmbedding) (v.trans iso.vertex.toEmbedding) ends (fun _ => nn i) (fun _ => bc i)

theorem lone_data (i : I) :
    let t := loneTree g N iso wn nl nn bc i
    t.m+1-t.n=Fintype.card (B i)+1-Fintype.card (External (W i)) ∧
    t.row.stationCount=1 ∧ (∑ j,(terminalPaths t.row.station j).card)=(terminalPaths N i).card ∧
    (∀ j,t.row.stationRank j=Fintype.card (B i)+1-Fintype.card (External (W i))) ∧
    ∀ e,∃ b : B i,t.edge e=iso.edge ⟨i,b⟩ := by
  let l := loneLabels N wn i
  let E := l.iso.symm.trans (loneIso N i)
  have mEq := Fintype.card_congr E.edge
  have nEq := Fintype.card_congr E.vertex
  have idx := Fintype.card_congr l.index
  simp only [Fintype.card_fin,Fintype.card_unit] at mEq nEq idx
  refine ⟨congrArg₂ (fun a b : ℕ => a+1-b) mEq nEq,idx,?_,?_,?_⟩
  · change (∑ j,(terminalPaths l.row.station j).card)=_
    have eq := l.index.sum_comp (fun _ : Unit => (terminalPaths N i).card)
    exact (sum_congr rfl (fun j _ => l.path_count j)).trans (eq.trans (by simp))
  · change ∀ j : Fin l.row.stationCount,l.row.stationRank j=_
    intro j; exact l.station_rank j
  · intro e
    exact ⟨E.edge e,rfl⟩

end
end DistinctCycleLengths.Structure
