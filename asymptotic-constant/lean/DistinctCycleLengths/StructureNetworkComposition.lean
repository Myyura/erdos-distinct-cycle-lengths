module
public import DistinctCycleLengths.RigidNetworks

/-! Associativity of the actual two-terminal network expansion. The
equivalences retain each individual edge label and both incidences. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open RigidApex TwoTrees
universe u v w s t r
variable {I : Type u} {X : Type v} {B : I → Type w} {W : I → Type s}
variable {D : Private B → Type t} {U : Private B → Type r}
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))
variable (M : (j : Private B) → D j → External (U j) × External (U j))

abbrev deepEdges (D : Private B → Type*) (i : I) := (b : B i) × D ⟨i,b⟩
abbrev deepPrivate (W : I → Type*) (U : Private B → Type*) (i : I) := W i ⊕ ((b : B i) × U ⟨i,b⟩)

def innerVertex (i : I) : (External (W i) ⊕ (b : B i) × U ⟨i,b⟩) ≃ External (deepPrivate W U i) :=
  Equiv.sumAssoc _ _ _

def composeNetworks (i : I) : deepEdges D i → External (deepPrivate W U i) × External (deepPrivate W U i) :=
  fun a => onEnds (innerVertex (W := W) (U := U) i)
    (expand (N i) (fun b => M ⟨i,b⟩) a)

def regroupEdges : Private (deepEdges D) ≃ Private D where
  toFun := fun ⟨i,b,e⟩ => ⟨⟨i,b⟩,e⟩
  invFun := fun ⟨⟨i,b⟩,e⟩ => ⟨i,b,e⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def regroupVertices : (X ⊕ Private (deepPrivate W U)) ≃ ((X ⊕ Private W) ⊕ Private U) where
  toFun
    | .inl x => .inl (.inl x)
    | .inr ⟨i,.inl w⟩ => .inl (.inr ⟨i,w⟩)
    | .inr ⟨i,.inr ⟨b,w⟩⟩ => .inr ⟨⟨i,b⟩,w⟩
  invFun
    | .inl (.inl x) => .inl x
    | .inl (.inr ⟨i,w⟩) => .inr ⟨i,.inl w⟩
    | .inr ⟨⟨i,b⟩,w⟩ => .inr ⟨i,.inr ⟨b,w⟩⟩
  left_inv := by rintro (x|⟨i,w|⟨b,w⟩⟩) <;> rfl
  right_inv := by rintro ((x|⟨i,w⟩)|⟨⟨i,b⟩,w⟩) <;> rfl

private theorem regroup_attach (i : I) (b : B i) (z : External (U ⟨i,b⟩)) :
    regroupVertices (W := W) (U := U) (port g i (innerVertex i (port (N i) b z))) =
      port (expand g N) ⟨i,b⟩ z := by
  have f (p : External (W i)) :
      regroupVertices (W := W) (U := U) (port g i (innerVertex i (.inl p))) = .inl (port g i p) := by
    rcases p with a|w
    · cases a <;> rfl
    · rfl
  rcases z with t|a
  · cases t
    · exact f (N i b).1
    · exact f (N i b).2
  · rfl

theorem expanded_composition (a : Private (deepEdges D)) :
    onEnds (regroupVertices (W := W) (U := U)) (expand g (composeNetworks N M) a) =
      expand (expand g N) M (regroupEdges a) := by
  rcases a with ⟨i,b,e⟩
  exact Prod.ext (regroup_attach g N i b (M ⟨i,b⟩ e).1) (regroup_attach g N i b (M ⟨i,b⟩ e).2)

theorem whole_vertex_equiv {A H Z : Type*} (h : A → H × H) (v : H ≃ Z) (hc : Whole h) :
    Whole (fun e => onEnds v (h e)) := by
  obtain ⟨⟨x,_⟩,same⟩ := hc
  refine ⟨⟨v x,trivial⟩,?_⟩
  intro c localc y _ z _
  obtain ⟨y,rfl⟩ := v.surjective y
  obtain ⟨z,rfl⟩ := v.surjective z
  exact same (c ∘ v) (fun e => localc e) y trivial z trivial

theorem composed_whole (i : I) (hn : Whole (N i)) (hm : ∀ b,Whole (M ⟨i,b⟩)) :
    Whole (composeNetworks N M i) :=
  whole_vertex_equiv _ _ (expand_connected (N i) _ hn hm)

theorem composed_rank [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
    [∀ j,Fintype (D j)] [∀ j,Fintype (U j)] (i : I) :
    labelledRank (composeNetworks N M i) = labelledRank (N i) + ∑ b,labelledRank (M ⟨i,b⟩) := by
  have eq := rank_expansion (N i) (fun b => M ⟨i,b⟩)
  have card := Fintype.card_congr (innerVertex (W := W) (U := U) i)
  unfold labelledRank at eq ⊢
  simpa only [←card] using eq

end DistinctCycleLengths.Structure
