module
public import DistinctCycleLengths.RootedPorts

/-! Substituting isomorphic child networks preserves the entire graph.
The child equivalences fix the named poles and carry private vertices
bijectively onto private vertices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {E W : Type} {h : E→External W×External W}
variable (R : Parsed h (.inl false) (.inl true))

theorem private_image (w : Fin R.net.insideCount) :
    ∃ z : W,R.iso.vertex (.inr w)=Sum.inr z := by
  cases hx : R.iso.vertex (.inr w) with
  | inr z => exact ⟨z,rfl⟩
  | inl b =>
    cases b
    · cases R.iso.vertex.injective (hx.trans R.first.symm)
    · cases R.iso.vertex.injective (hx.trans R.last.symm)

def Parsed.innerEquiv : Fin R.net.insideCount ≃ W := Equiv.ofBijective
  (fun w => (private_image R w).choose) ⟨by
    intro a b eq
    apply Sum.inr_injective (α:=Bool)
    apply R.iso.vertex.injective
    exact (private_image R a).choose_spec.trans ((congrArg Sum.inr eq).trans (private_image R b).choose_spec.symm),by
    intro z
    obtain ⟨b,hb⟩ := R.iso.vertex.surjective (.inr z)
    rcases b with t|w
    · cases t
      · simp [R.first] at hb
      · simp [R.last] at hb
    · exact ⟨w,Sum.inr.inj ((private_image R w).choose_spec.symm.trans hb)⟩⟩

theorem Parsed.private_vertex (w : Fin R.net.insideCount) :
    R.iso.vertex (.inr w)=Sum.inr (R.innerEquiv w) := (private_image R w).choose_spec

variable {I X : Type} {A Z : I→Type} (g : I→X×X)
variable {M : (i : I)→A i→External (Z i)×External (Z i)}
variable (T : (i : I)→Parsed (M i) (.inl false) (.inl true))

def Parsed.expandIso : EndpointIso (expand g (fun i => (T i).net.graph)) (expand g M) where
  edge := Equiv.sigmaCongrRight (fun i => (T i).iso.edge)
  vertex := Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight (fun i => (T i).innerEquiv))
  incidence := by
    let v := Equiv.sumCongr (Equiv.refl X) (Equiv.sigmaCongrRight (fun i => (T i).innerEquiv))
    have pin (i : I) (z : External (Fin (T i).net.insideCount)) :
        v (port g i z)=port g i ((T i).iso.vertex z) := by
      rcases z with b|w
      · cases b
        · rw [(T i).first]; rfl
        · rw [(T i).last]; rfl
      · rw [(T i).private_vertex]; rfl
    rintro ⟨i,e⟩
    change onEnds v (onEnds (port g i) ((T i).net.graph e)) =
      onEnds (port g i) (M i ((T i).iso.edge e))
    rw [←(T i).iso.incidence]
    exact Prod.ext (pin i _) (pin i _)

end DistinctCycleLengths.NetworkBudget
end
