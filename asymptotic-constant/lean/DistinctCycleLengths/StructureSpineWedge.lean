module
public import DistinctCycleLengths.StructureSpineShape
public import DistinctCycleLengths.StructureTransferEmbedding
public import DistinctCycleLengths.StructureSeriesParallelTransfer

/-! The wedge of rooted station spines is the parallel expansion of the
child spines. Both root and hub are identified and private labels are retained. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure.StationSpine
open Finset TwoTrees Mesh Mesh.Subdivision RigidApex Stations NetworkBudget
open scoped Classical
variable {P : Type} (N : P→Network) (S : StationSpine (P:=P))
abbrev privateVertices := fun i => Fin (N (S.owner i)).insideCount
abbrev privateEdges := fun i => Fin (N (S.owner i)).edgeCount
abbrev interior := {z : S.V // z≠S.root} ⊕ Private (S.privateVertices N)

def poleEncoding : OutV S.V (S.privateVertices N) ≃ External (S.interior N) where
  toFun
    | .inl none => .inl true
    | .inl (some v) => if h : v=S.root then .inl false else .inr (.inl ⟨v,h⟩)
    | .inr w => .inr (.inr w)
  invFun
    | .inl true => .inl none
    | .inl false => .inl (some S.root)
    | .inr (.inl v) => .inl (some v.val)
    | .inr (.inr w) => .inr w
  left_inv := by
    rintro ((_ | v)|w)
    · rfl
    · by_cases h : v=S.root <;> simp [h]
    · rfl
  right_inv := by
    rintro ((_ | _)|(v|w))
    · simp
    · rfl
    · simp [v.property]
    · rfl

def asNetwork (e : OutE S.A (S.privateEdges N)) := onEnds (S.poleEncoding N) (S.graph N e)
def networkIso : EndpointIso (S.graph N) (S.asNetwork N) := ⟨Equiv.refl _,S.poleEncoding N,fun _ => rfl⟩

variable {J : Type} [Fintype J] (S : J→StationSpine (P:=P))
def wedgeEdges : OutE (wedge S).A ((wedge S).privateEdges N) ≃ Private (fun i => OutE (S i).A ((S i).privateEdges N)) where
  toFun | .inl ⟨i,a⟩ => ⟨i,.inl a⟩ | .inr ⟨⟨i,j⟩,b⟩ => ⟨i,.inr ⟨j,b⟩⟩
  invFun | ⟨i,.inl a⟩ => .inl ⟨i,a⟩ | ⟨i,.inr ⟨j,b⟩⟩ => .inr ⟨⟨i,j⟩,b⟩
  left_inv := by rintro (⟨i,a⟩|⟨⟨i,j⟩,b⟩) <;> rfl
  right_inv := by rintro ⟨i,a|⟨j,b⟩⟩ <;> rfl

def wedgeVerts : OutV (wedge S).V ((wedge S).privateVertices N) ≃ Bool ⊕ Private (fun i => (S i).interior N) where
  toFun
    | .inl none => .inl true
    | .inl (some none) => .inl false
    | .inl (some (some v)) => .inr ⟨v.1,.inl v.2⟩
    | .inr ⟨⟨i,j⟩,b⟩ => .inr ⟨i,.inr ⟨j,b⟩⟩
  invFun
    | .inl true => .inl none
    | .inl false => .inl (some none)
    | .inr ⟨i,.inl v⟩ => .inl (some (some ⟨i,v⟩))
    | .inr ⟨i,.inr ⟨j,b⟩⟩ => .inr ⟨⟨i,j⟩,b⟩
  left_inv := by rintro ((_ | (_|⟨i,v⟩))|⟨⟨i,j⟩,b⟩) <;> rfl
  right_inv := by rintro ((_ | _)|⟨i,v|⟨j,b⟩⟩) <;> rfl

def parallelPoles (_ : J) := (false,true)

def wedgeIso : EndpointIso ((wedge S).graph N) (expand (parallelPoles (J:=J)) (fun i => (S i).asNetwork N)) where
  edge := wedgeEdges N S
  vertex := wedgeVerts N S
  incidence e := by
    have spine (i) (v : (S i).V) : wedgeVerts N S (.inl (some (putVertex S i v))) =
        port parallelPoles i ((S i).poleEncoding N (.inl (some v))) := by
      by_cases eq : v=(S i).root <;> simp [putVertex,eq,wedgeVerts,poleEncoding,port,parallelPoles]
    have stationPort (i) (j : (S i).I) (z : External (Fin (N ((S i).owner j)).insideCount)) :
        wedgeVerts N S (outPort (wedge S).site ⟨i,j⟩ z) =
        port parallelPoles i ((S i).poleEncoding N (outPort (S i).site j z)) := by
      rcases z with (_|_)|w
      · exact spine i _
      · rfl
      · rfl
    rcases e with ⟨i,a⟩|⟨⟨i,j⟩,b⟩
    · exact Prod.ext (spine i ((S i).tree a).1) (spine i ((S i).tree a).2)
    · exact Prod.ext (stationPort i j ((N ((S i).owner j)).graph b).1) (stationPort i j ((N ((S i).owner j)).graph b).2)

end DistinctCycleLengths.Structure.StationSpine
