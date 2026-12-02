module
public import DistinctCycleLengths.RigidSplitLinks
public import DistinctCycleLengths.MeshSubdivisionBlock

/-! Incidence under subdivision of a link at a promoted internal vertex. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.Pins
open Mesh.Subdivision TwoTrees Structure
open scoped Classical
variable {I V : Type*} {d : I → ℕ} (P : Pins d) (g : I → V × V)

@[local simp] private theorem zero_point {A X : Type*} (g : A → X × X) (l : A → ℕ) (i : A) :
    point g l i 0=.inl (g i).1 := by simp [point]

@[local simp] private theorem last_point {A X : Type*} (g : A → X × X) (l : A → ℕ) (i : A) :
    point g l i (l i+1)=.inl (g i).2 := by simp [point]

@[local simp] private theorem inner_point {A X : Type*} (g : A → X × X) (l : A → ℕ) (i : A)
    (j : Fin (l i)) : point g l i (j.val+1)=.inr ⟨i,j⟩ := by simp [point,j.isLt]

def endpoint (i : I) : V ⊕ P.Pos := if h : i∈P.selected then .inr ⟨i,h⟩ else .inl (g i).2

def splitGraph : P.Piece → (V ⊕ P.Pos) × (V ⊕ P.Pos)
  | .inl i => (.inl (g i).1,P.endpoint g i)
  | .inr p => (.inr p,.inl (g p.val).2)

private theorem front_last (i : I) :
    P.priorNode (.inl (P.endpoint g i))=point g d i (P.front i+1) := by
  by_cases h : i∈P.selected
  · let p : P.Pos := ⟨i,h⟩
    have val : P.front i=(P.index p).val := by simp [front,h,p]
    rw [val];simp [endpoint,h,priorNode,p]
  · simp [endpoint,h,priorNode,front]

private theorem front_point (i : I) {t : ℕ} (lt : t≤P.front i+1) :
    P.priorNode (point (P.splitGraph g) P.size (.inl i) t)=point g d i t := by
  rcases index_cases lt with rfl|rfl|⟨j,rfl⟩
  · rfl
  · change P.priorNode (point (P.splitGraph g) P.size (.inl i) (P.size (.inl i)+1))=_
    rw [last_point]
    exact P.front_last g i
  · let j' : Fin (d i) := ⟨j.val,lt_of_lt_of_le j.isLt (P.front_le i)⟩
    have l : point (P.splitGraph g) P.size (.inl i) (j.val+1)=.inr ⟨.inl i,j⟩ := inner_point (P.splitGraph g) P.size (.inl i) j
    change _=point g d i (j'.val+1)
    rw [l,inner_point];rfl

private theorem back_point (p : P.Pos) {t : ℕ} (lt : t≤P.back p+1) :
    P.priorNode (point (P.splitGraph g) P.size (.inr p) t)=point g d p.val ((P.index p).val+1+t) := by
  rcases index_cases lt with rfl|rfl|⟨j,rfl⟩
  · simp [splitGraph,priorNode]
  · have n : (P.index p).val+1+(P.back p+1)=d p.val+1 := by
      have := (P.index p).isLt;unfold back;omega
    rw [n]
    change P.priorNode (point (P.splitGraph g) P.size (.inr p) (P.size (.inr p)+1))=_
    simp [splitGraph,priorNode]
  · let u : Fin (d p.val) := ⟨(P.index p).val+1+j.val,by
      have len := j.isLt;have pos := (P.index p).isLt;unfold back at len;omega⟩
    have l : point (P.splitGraph g) P.size (.inr p) (j.val+1)=.inr ⟨.inr p,j⟩ := inner_point (P.splitGraph g) P.size (.inr p) j
    rw [l,←Nat.add_assoc];change _=point g d p.val (u.val+1)
    rw [inner_point];rfl

theorem split_incidence (z : Seg P.size) :
    onEnds P.priorNode (segments (P.splitGraph g) P.size z) = segments g d (P.priorEdge z) := by
  rcases z with ⟨(i|p),t⟩
  · apply Prod.ext
    · simp only [priorEdge,onEnds,left_point];exact P.front_point g i t.isLt.le
    · simp only [priorEdge,onEnds,right_point];exact P.front_point g i t.isLt
  · apply Prod.ext
    · simp only [priorEdge,onEnds,left_point];exact P.back_point g p t.isLt.le
    · simp only [priorEdge,onEnds,right_point]
      simpa only [Nat.add_assoc] using P.back_point g p t.isLt

def splitIso : EndpointIso (segments (P.splitGraph g) P.size) (segments g d) where
  edge := Equiv.ofBijective _ P.priorEdge_bijective
  vertex := Equiv.ofBijective _ P.priorNode_bijective
  incidence := P.split_incidence g

end DistinctCycleLengths.RigidApex.Pins
