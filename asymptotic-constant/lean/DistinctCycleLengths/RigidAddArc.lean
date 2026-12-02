module
public import DistinctCycleLengths.RigidBGEars

/-! Adding a fresh ear after promoting its ends. The old and new edge
images are disjoint and every old edge retains its label in the ambient graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.Drawing
open SimpleGraph Mesh.Subdivision
open scoped Classical
variable {X V I : Type*} {H : SimpleGraph X} {g : I → V × V} {d : I → ℕ}
variable (D : Drawing H g d) (a b : V)
variable (A : Arc H D.old D.used (D.vertex (.inl a)) (D.vertex (.inl b)))

def withArc (g : I → V × V) (a b : V) : Option I → V × V | none => (a,b) | some i => g i

def withLength (d : I → ℕ) (l : ℕ) : Option I → ℕ | none => l | some i => d i

def arcEdgeEquiv (d : I → ℕ) (l : ℕ) : Seg (withLength d l) ≃ Seg d ⊕ Fin (l+1) where
  toFun | ⟨none,k⟩ => .inr k | ⟨some i,k⟩ => .inl ⟨i,k⟩
  invFun | .inl ⟨i,k⟩ => ⟨some i,k⟩ | .inr k => ⟨none,k⟩
  left_inv := by rintro ⟨(_|i),_⟩ <;> rfl
  right_inv := by rintro (⟨i,k⟩|k) <;> rfl

def arcVertexEquiv (d : I → ℕ) (l : ℕ) : Node V (withLength d l) ≃ Node V d ⊕ Fin l where
  toFun | .inl v => .inl (.inl v) | .inr ⟨none,k⟩ => .inr k | .inr ⟨some i,k⟩ => .inl (.inr ⟨i,k⟩)
  invFun | .inl (.inl v) => .inl v | .inl (.inr ⟨i,k⟩) => .inr ⟨some i,k⟩ | .inr k => .inr ⟨none,k⟩
  left_inv := by rintro (v|⟨(_|i),k⟩) <;> rfl
  right_inv := by rintro ((v|⟨i,k⟩)|k) <;> rfl

def addEdge : Seg (withLength d A.inner) ↪ H.edgeSet :=
  (arcEdgeEquiv d A.inner).toEmbedding.trans ⟨Sum.elim D.edge A.edge,by
    rintro (p|p) (q|q) eq
    · exact congrArg Sum.inl (D.edge.injective eq)
    · exact (A.newEdge q ⟨p,congrArg Subtype.val eq⟩).elim
    · exact (A.newEdge p ⟨q,congrArg Subtype.val eq.symm⟩).elim
    · exact congrArg Sum.inr (A.edge.injective eq)⟩

def addVertex : Node V (withLength d A.inner) ↪ X :=
  (arcVertexEquiv d A.inner).toEmbedding.trans ⟨Sum.elim D.vertex (fun j => A.vertex j.succ.castSucc),by
    rintro (p|p) (q|q) eq
    · exact congrArg Sum.inl (D.vertex.injective eq)
    · exact (A.privateNode q ⟨p,eq⟩).elim
    · exact (A.privateNode p ⟨q,eq.symm⟩).elim
    · exact congrArg Sum.inr (Fin.ext (by have n := congrArg Fin.val (A.vertex.injective eq);simpa using n))⟩

def addArc : Drawing H (withArc g a b) (withLength d A.inner) where
  edge := D.addEdge a b A
  vertex := D.addVertex a b A
  incidence := by
    rintro ⟨(_|i),k⟩
    · have left : D.addVertex a b A (segments (withArc g a b) (withLength d A.inner) ⟨none,k⟩).1=A.vertex k.castSucc := by
        cases k using Fin.cases with
        | zero => exact A.first.symm
        | succ j => rfl
      have right : D.addVertex a b A (segments (withArc g a b) (withLength d A.inner) ⟨none,k⟩).2=A.vertex k.succ := by
        cases k using Fin.lastCases with
        | last => simp only [segments,Fin.lastCases_last];exact A.last.symm
        | cast j => simp only [segments,Fin.lastCases_castSucc];rfl
      change s(_,_)=s(A.vertex k.castSucc,A.vertex k.succ);rw [left,right]
    · have left : D.addVertex a b A (segments (withArc g a b) (withLength d A.inner) ⟨some i,k⟩).1=D.vertex (segments g d ⟨i,k⟩).1 := by
        cases k using Fin.cases <;> rfl
      have right : D.addVertex a b A (segments (withArc g a b) (withLength d A.inner) ⟨some i,k⟩).2=D.vertex (segments g d ⟨i,k⟩).2 := by
        change Fin (d i+1) at k
        change D.addVertex a b A (Fin.lastCases (n := d i) (.inl (g i).2)
          (fun j : Fin (d i) => (Sum.inr ⟨some i,j⟩ : Node V (withLength d A.inner))) k) =
          D.vertex (Fin.lastCases (n := d i) (.inl (g i).2)
          (fun j => (Sum.inr ⟨i,j⟩ : Node V d)) k)
        cases k using Fin.lastCases <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc] <;> rfl
      exact (congrArg₂ Sym2.mk left right).trans (D.incidence _)

theorem addArc_contains {l : H.edgeSet} (old : l∈Set.range D.edge) :
    l∈Set.range (D.addArc a b A).edge := by
  obtain ⟨⟨i,k⟩,rfl⟩ := old
  exact ⟨⟨some i,k⟩,rfl⟩

theorem addArc_size [Fintype I] : Fintype.card (Seg (withLength d A.inner)) =
    Fintype.card (Seg d) + (A.inner+1) := by
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr (arcEdgeEquiv d A.inner)

end DistinctCycleLengths.RigidApex.Drawing
