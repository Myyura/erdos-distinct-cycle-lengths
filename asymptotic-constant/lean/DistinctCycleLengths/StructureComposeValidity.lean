module
public import DistinctCycleLengths.StructureMarkedExpansion
public import DistinctCycleLengths.StructureTwoSumExpansion

/-! Closure and positive-rank accounting for nested two-terminal networks. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.Subdivision
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V]

theorem marked_edge_connected (g : E → V × V) {u v : V} (uv : u≠v) (conn : Whole g)
    (bic : BiconnectedOn (markedClosure g u v) univ univ) (e : Option E) :
    VertexConnected (markedClosure g u v) (fun _ => True) (· ≠ e) := by
  let h := markedClosure g u v
  have whole : Whole h := by simpa [h,Whole,alive] using bic none
  have del (x : V) : afterDelete h x := by simpa [h,alive,afterDelete] using bic (some x)
  by_cases third : ∃ z, z ≠ (h e).1 ∧ z ≠ (h e).2
  · exact delete_edge h e whole del third
  have either (x : V) : x=u ∨ x=v := by
    have cases (y : V) : y = (h e).1 ∨ y = (h e).2 := by
      by_contra! no
      exact third ⟨y,no⟩
    rcases cases x with hx|hx <;> rcases cases u with hu|hu <;> rcases cases v with hv|hv <;> grind
  refine ⟨⟨u,trivial⟩,?_⟩
  intro c align x _ y _
  have eq : c u=c v := by
    cases e with
    | none => exact conn.2 c (fun i _ => align (some i) (by simp)) u trivial v trivial
    | some e => exact align none (by simp) trivial trivial
  rcases either x with rfl|rfl <;> rcases either y with rfl|rfl <;> first | rfl | exact eq | exact eq.symm

variable {I X : Type*} {B W : I → Type*} {D U : Private B → Type*}
variable (N : (i : I) → B i → External (W i) × External (W i))
variable (M : (j : Private B) → D j → External (U j) × External (U j))
variable [∀ i,Fintype (B i)] [∀ i,Fintype (W i)] [∀ j,Fintype (D j)] [∀ j,Fintype (U j)]

theorem composed_closed (i : I) (nl : ∀ e,(N i e).1 ≠ (N i e).2) (conn : Whole (N i))
    (bic : BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
    (hM : ∀ b,Whole (M ⟨i,b⟩)) (clM : ∀ b,BiconnectedOn
      (markedClosure (M ⟨i,b⟩) (.inl false) (.inl true)) univ univ) :
    BiconnectedOn (markedClosure (composeNetworks N M i) (.inl false) (.inl true)) univ univ := by
  let q := innerVertex (W := W) (U := U) i
  let iso : EndpointIso (expand (N i) (fun b => M ⟨i,b⟩)) (composeNetworks N M i) :=
    ⟨Equiv.refl _,q,fun _ => rfl⟩
  have uv : (Sum.inl false : External (W i)) ≠ .inl true := by simp
  exact (iso.mark (.inl (.inl false)) (.inl (.inl true))).bi
    (marked_expansion_closed (N i) (fun b => M ⟨i,b⟩) _ _ uv nl bic
      (marked_edge_connected _ uv conn bic) hM clM)

variable {A Z : Type*} {g : A → Z × Z} {F H : Type*} {h : F → H × H}
def EndpointIso.expand (iso : EndpointIso g h) {P R : F → Type*}
    (net : (j : F) → P j → External (R j) × External (R j)) :
    EndpointIso (RigidApex.expand g (fun j => net (iso.edge j))) (RigidApex.expand h net) where
  edge := Equiv.sigmaCongrLeft iso.edge
  vertex := Equiv.sumCongr iso.vertex (Equiv.sigmaCongrLeft iso.edge)
  incidence := by
    rintro ⟨i,e⟩
    have eq (z : External (R (iso.edge i))) :
        Equiv.sumCongr iso.vertex (Equiv.sigmaCongrLeft iso.edge) (port g i z) =
        port h (iso.edge i) z := by
      rcases z with a|w
      · cases a
        · exact congrArg (fun t : H × H => Sum.inl t.1) (iso.incidence i)
        · exact congrArg (fun t : H × H => Sum.inl t.2) (iso.incidence i)
      · rfl
    exact Prod.ext (eq (net (iso.edge i) e).1) (eq (net (iso.edge i) e).2)

end DistinctCycleLengths.Structure
