module
public import DistinctCycleLengths.StructureGraphIso

/-! Adding a real terminal mark commutes with network substitution, by
assigning the mark a one-edge network with no private vertices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.Subdivision
open scoped Classical
universe u v z a
variable {I : Type u} {X : Type v} {B : I → Type z} {W : I → Type a}

def unitNetwork : PUnit.{z+1} → External PEmpty.{a+1} × External PEmpty.{a+1} :=
  fun _ => (.inl false,.inl true)
theorem unit_whole : Whole unitNetwork.{z,a} := by
  refine ⟨⟨.inl false,trivial⟩,?_⟩
  intro c h x _ y _
  have eq := h PUnit.unit trivial trivial trivial
  rcases x with x|x <;> rcases y with y|y
  · cases x <;> cases y <;> first | rfl | exact eq | exact eq.symm
  · exact nomatch y
  · exact nomatch x
  · exact nomatch x
theorem unit_closed : BiconnectedOn (markedClosure unitNetwork.{z,a} (.inl false) (.inl true)) univ univ := by
  have complete := unit_whole.{z,a}
  intro ban
  cases ban with
  | none =>
    simp only [alive,ne_eq,reduceCtorEq,not_false_eq_true,mem_univ,and_self]
    exact ⟨complete.1,fun c h => complete.2 c (fun e => h (some e))⟩
  | some x =>
    rcases x with b|q
    · refine ⟨⟨.inl (!b),mem_univ _,by cases b <;> simp [alive]⟩,?_⟩
      rintro c _ (x|q) hx (y|r) hy
      · cases b <;> cases x <;> cases y <;> simp_all [alive]
      · exact nomatch r
      · exact nomatch q
      · exact nomatch q
    · exact nomatch q

def withUnit (F : I → Type a) (i : Option I) : Type a :=
  match i with | none => PUnit | some i => F i
def withEmpty (F : I → Type a) (i : Option I) : Type a :=
  match i with | none => PEmpty | some i => F i

instance [∀ i,Fintype (B i)] (i : Option I) : Fintype (withUnit B i) :=
  match i with | none => inferInstanceAs (Fintype PUnit) | some i => inferInstanceAs (Fintype (B i))
instance [∀ i,Fintype (W i)] (i : Option I) : Fintype (withEmpty W i) :=
  match i with | none => inferInstanceAs (Fintype PEmpty) | some i => inferInstanceAs (Fintype (W i))

variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))
variable (u v : X)
def markNetwork : (i : Option I) → withUnit B i → External (withEmpty W i) × External (withEmpty W i)
  | none => unitNetwork
  | some i => N i

def unmarkVertices : (X ⊕ Private (withEmpty W)) ≃ (X ⊕ Private W) := {
    toFun := fun | .inl x => .inl x | .inr ⟨none,w⟩ => nomatch w | .inr ⟨some i,w⟩ => .inr ⟨i,w⟩
    invFun := fun | .inl x => .inl x | .inr ⟨i,w⟩ => .inr ⟨some i,w⟩
    left_inv := by rintro (x|⟨_|i,w⟩); rfl; exact nomatch w; rfl
    right_inv := by rintro (x|⟨i,w⟩) <;> rfl }

def markExpansionIso : EndpointIso (expand (markedClosure g u v) (markNetwork N))
    (markedClosure (expand g N) (.inl u) (.inl v)) where
  edge := {
    toFun := fun | ⟨none,_⟩ => none | ⟨some i,e⟩ => some ⟨i,e⟩
    invFun := fun | none => ⟨none,PUnit.unit⟩ | some ⟨i,e⟩ => ⟨some i,e⟩
    left_inv := by rintro ⟨_|i,e⟩; cases e; rfl; rfl
    right_inv := by rintro (_|⟨i,e⟩) <;> rfl }
  vertex := unmarkVertices
  incidence := by
    rintro ⟨_|i,e⟩
    · rfl
    · have atPort (w : External (W i)) : unmarkVertices (port (markedClosure g u v) (some i) w) = port g i w := by
        rcases w with b|w
        · cases b <;> rfl
        · rfl
      exact Prod.ext (atPort (N i e).1) (atPort (N i e).2)

theorem marked_expansion_closed [Fintype I] [Fintype X] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
    (ne : u ≠ v) (nl : ∀ i,(g i).1 ≠ (g i).2)
    (hc : BiconnectedOn (markedClosure g u v) univ univ)
    (edgeConn : ∀ e, VertexConnected (markedClosure g u v) (fun _ => True) (· ≠ e))
    (hN : ∀ i,Whole (N i)) (closed : ∀ i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ) :
    BiconnectedOn (markedClosure (expand g N) (.inl u) (.inl v)) univ univ := by
  apply (markExpansionIso g N u v).bi
  apply expanded_biconnected (markedClosure g u v) (markNetwork N) _ hc edgeConn
  · rintro (_|i)
    · exact unit_whole
    · exact hN i
  · rintro (_|i)
    · exact unit_closed
    · exact closed i
  · rintro (_|i)
    · exact ne
    · exact nl i

end DistinctCycleLengths.Structure
