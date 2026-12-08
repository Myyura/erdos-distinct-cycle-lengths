module
public import DistinctCycleLengths.OpeningRecursiveState

/-! Edge injections back to a parent in a rooted expansion. Their
images retain both the child index and the child's private edge label. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh TwoTrees RigidApex NetworkBudget
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {N : V→Network}
variable {x : V} (Z : Frame ρ N x)
variable {E W : Type*} {g : E→W×W}
abbrev Expanded := expand Z.graph (fun i => (N (Z.child i).val).graph)
abbrev Raw := Private (fun i => Fin (N (Z.child i).val).edgeCount)

def childEdge (i : Fin Z.d) : Fin (N (Z.child i).val).edgeCount ↪ Raw Z :=
  ⟨fun b => ⟨i,b⟩, fun _ _ h => by simpa using h⟩

def childPort (i : Fin Z.d) (nl : (Z.graph i).1≠(Z.graph i).2) :
    EndpointEmbedding (N (Z.child i).val).graph (Expanded Z) where
  edge := childEdge Z i
  vertex := ⟨port (W:=fun i => Fin (N (Z.child i).val).insideCount) Z.graph i,port_injective Z.graph i nl⟩
  incidence _ := Or.inl rfl

def pushExpanded (T : CycleTransfer g (Expanded Z)) : CycleTransfer g (N x).graph :=
  T.trans ((Z.expansion.embedding.openTransfer (.inl Z.left) (.inl Z.right)).close)

def pushChild (i : Fin Z.d) (nl : (Z.graph i).1≠(Z.graph i).2)
    (T : CycleTransfer g (N (Z.child i).val).graph) : CycleTransfer g (N x).graph :=
  pushExpanded Z (T.trans (((childPort Z i nl).openTransfer (.inl false) (.inl true)).close))

theorem pushExpanded_group (T : CycleTransfer g (Expanded Z)) (a) :
    (pushExpanded Z T).group a=(T.group a).map Z.expansion.edge.toEmbedding := by
  classical
  ext e
  simp only [pushExpanded,CycleTransfer.trans,OpenTransfer.close,EndpointEmbedding.openTransfer,EndpointIso.embedding,mem_biUnion,mem_map,mem_singleton,Equiv.toEmbedding_apply,eq_comm (a:=e)]

theorem pushExpanded_hit_iff (T : CycleTransfer g (Expanded Z)) (a) (b : Raw Z) :
    Z.expansion.edge b ∈ (pushExpanded Z T).group a ↔ b∈T.group a := by
  rw [pushExpanded_group]; simp

theorem pushChild_group (i : Fin Z.d) (nl) (T : CycleTransfer g (N (Z.child i).val).graph) (a) :
    (pushChild Z i nl T).group a=(T.group a).map ((childEdge Z i).trans Z.expansion.edge.toEmbedding) := by
  classical
  rw [pushChild,pushExpanded_group,←map_map]
  congr 1
  ext e
  simp only [CycleTransfer.trans,OpenTransfer.close,EndpointEmbedding.openTransfer,childPort,mem_biUnion,mem_map,mem_singleton,eq_comm (a:=e)]

theorem pushChild_hit_iff (i : Fin Z.d) (nl) (T : CycleTransfer g (N (Z.child i).val).graph)
    (a) (b : Raw Z) : Z.expansion.edge b∈(pushChild Z i nl T).group a ↔ b∈(T.group a).map (childEdge Z i) := by
  rw [pushChild_group,←map_map]; simp

theorem pushChild_child (i : Fin Z.d) (nl) (T : CycleTransfer g (N (Z.child i).val).graph)
    (a) (b : Fin (N (Z.child i).val).edgeCount) :
    Z.expansion.edge ⟨i,b⟩ ∈(pushChild Z i nl T).group a ↔ b∈T.group a := by
  rw [pushChild_hit_iff]
  change childEdge Z i b∈_ ↔ _
  simp

end DistinctCycleLengths.Structure.NetworkRecursion
