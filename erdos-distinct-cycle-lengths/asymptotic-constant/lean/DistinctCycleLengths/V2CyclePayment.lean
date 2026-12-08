module
public import DistinctCycleLengths.V2TwoState
public import DistinctCycleLengths.EvenCircuits

/-! A payment indexed by distinct actual graph cycles. A state label may be
the average of that cycle's finite distribution of atoms. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Mesh.EarCount
open scoped Classical
noncomputable section
attribute [local instance 3000] Classical.propDecidable

structure Payment {E V : Type} (g : E → V × V) where
  I : Type
  finite : Fintype I
  edges : I → Finset E
  valid : ∀ i, Circuit g (edges i)
  unique : Function.Injective edges
  label : I → Fin 2 → Label

attribute [instance] Payment.finite

namespace Payment
variable {E V : Type} {g : E → V × V} (D : Payment g)
def load (s : Fin 2) (e : E) : ℝ := ∑ i, if e ∈ D.edges i then (D.label i s).weight else 0
def height (s : Fin 2) : ℝ := ∑ i, (D.label i s).height

def UnitLoads : Prop := ∀ s e, D.load s e=1
def Allowed (A : (Fin 2 → Label) → Prop) : Prop := ∀ i, A (D.label i)
def Pays [Fintype E] [Fintype V] (μ : Fin 2 → ℝ) : Prop :=
  2*((Fintype.card E:ℝ)-Fintype.card V+1) ≤ ∑ s, μ s * D.height s

end Payment

abbrev Coverage {E V : Type} [Fintype E] [Fintype V] (g : E → V × V)
    (μ : Fin 2 → ℝ) (A : (Fin 2 → Label) → Prop) : Prop :=
  ∃ D : Payment g, D.UnitLoads ∧ D.Allowed A ∧ D.Pays μ

end
end DistinctCycleLengths.V2.TwoState
