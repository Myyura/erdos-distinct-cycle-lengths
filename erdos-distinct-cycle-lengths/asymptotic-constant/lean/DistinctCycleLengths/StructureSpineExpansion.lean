module
public import DistinctCycleLengths.StructureSpineTerminals
public import DistinctCycleLengths.StructureExpansionEmbedding
public import DistinctCycleLengths.StructureMarkedExpansion

/-! A spine with stations is an expansion of its tree edges and spokes.
Each one-edge tree child may be replaced by any actual terminal path. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount Stations NetworkBudget
open scoped Classical
variable {E X : Type} [Fintype E] [Fintype X] [DecidableEq X]
def pathTransfer (g : E→X×X) {x y : X} (xy : x≠y) (R : Finset E) (route : PathSet g x y R) :
    OpenTransfer (unitNetwork : PUnit→External PEmpty.{1}×External PEmpty.{1}) (.inl false) (.inl true) g x y := by
  let gr (_ : PUnit) := R
  have codes (s : Finset PUnit) : s=∅ ∨ s={PUnit.unit} := by
    by_cases e : PUnit.unit∈s
    · right; ext z; cases z; simp [e]
    · left; ext z; cases z; simp [e]
  have parity (s : Finset PUnit) (p : ZMod 2) :
      Flow (unitNetwork : PUnit→External PEmpty.{1}×External PEmpty.{1}) (.inl false) (.inl true) s p ↔
      (p=0 ∧ s=∅) ∨ (p=1 ∧ s={PUnit.unit}) := by
    rcases codes s with rfl|rfl <;> rcases (show ∀p:ZMod 2,p=0 ∨ p=1 by decide) p with rfl|rfl <;>
      simp [Flow,unitNetwork,moment] <;> exact ⟨Pole,by simp [Pole]⟩
  have v := (path_parity g xy route).1
  refine ⟨gr,fun _ => route.1.1,fun _ _ h => (h (Subsingleton.elim _ _)).elim,?_,?_⟩
  · intro s p f
    rcases (parity _ _).mp f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [Flow,moment]
    · simpa [Flow,gr] using v
  · intro s t p sub f
    have inc : t⊆R := by
      intro e he
      obtain ⟨_,_,hit⟩ := mem_biUnion.mp (sub he)
      exact hit
    rcases flow_in_path xy route inc f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨∅,empty_subset _,by simp,(parity ..).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    · have inside : PUnit.unit∈s := by
        obtain ⟨e,he⟩ := route.1.1
        obtain ⟨⟨⟩,hs,_⟩ := mem_biUnion.mp (sub he)
        exact hs
      exact ⟨{PUnit.unit},singleton_subset_iff.mpr inside,by simp [gr],(parity ..).mpr (Or.inr ⟨rfl,rfl⟩)⟩

namespace StationSpine
variable {P : Type} (N : P→Network) (S : StationSpine (P:=P))
def skeleton : S.A⊕S.I→Option S.V×Option S.V
  | .inl a => onEnds some (S.tree a)
  | .inr i => (some (S.site i),none)
def baseEdges : S.A⊕S.I→Type | .inl _ => PUnit | .inr i => Fin (N (S.owner i)).edgeCount
def basePrivate : S.A⊕S.I→Type | .inl _ => PEmpty.{1} | .inr i => Fin (N (S.owner i)).insideCount
instance sizeBaseEdges (i) : Fintype (S.baseEdges N i) := by cases i <;> dsimp [baseEdges] <;> infer_instance
instance sizeBasePrivate (i) : Fintype (S.basePrivate N i) := by cases i <;> dsimp [basePrivate] <;> infer_instance
def baseNet (i) : S.baseEdges N i → External (S.basePrivate N i) × External (S.basePrivate N i) := by
  cases i with
  | inl a => exact unitNetwork
  | inr i => exact (N (S.owner i)).graph

def asExpansion : EndpointIso (S.graph N) (expand S.skeleton (S.baseNet N)) where
  edge := {
    toFun := fun | .inl a => ⟨.inl a,PUnit.unit⟩ | .inr ⟨i,b⟩ => ⟨.inr i,b⟩
    invFun := fun | ⟨.inl a,_⟩ => .inl a | ⟨.inr i,b⟩ => .inr ⟨i,b⟩
    left_inv := by rintro (a|⟨i,b⟩) <;> rfl
    right_inv := by rintro ⟨a|i,b⟩; cases b; rfl; rfl }
  vertex := {
    toFun := Sum.map id (fun p : Private (S.privateVertices N) => (⟨.inr p.1,p.2⟩ : Private (S.basePrivate N)))
    invFun := fun | .inl v => .inl v | .inr ⟨.inl _,z⟩ => nomatch z | .inr ⟨.inr i,w⟩ => .inr ⟨i,w⟩
    left_inv := by rintro (v|⟨i,w⟩) <;> rfl
    right_inv := by rintro (v|⟨a|i,w⟩); rfl; exact nomatch w; rfl }
  incidence := by
    rintro (a|⟨i,b⟩)
    · rfl
    · have portEq (z : External (Fin (N (S.owner i)).insideCount)) :
        (Sum.map id (fun p : Private (S.privateVertices N) => (⟨.inr p.1,p.2⟩ : Private (S.basePrivate N))))
          (outPort S.site i z) = port S.skeleton (.inr i) z := by rcases z with (_|_)|w <;> rfl
      exact Prod.ext (portEq ((N (S.owner i)).graph b).1) (portEq ((N (S.owner i)).graph b).2)

end StationSpine
end DistinctCycleLengths.Structure
