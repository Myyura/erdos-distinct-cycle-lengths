module
public import DistinctCycleLengths.StructureCenterBounds

/-! A parallel edge class can be made the centre of the expansion. The
remaining skeleton, with a new edge across its poles, is biconnected.
Deleting that edge leaves a connected two-terminal network whenever
there is a third skeleton vertex. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision
open scoped Classical
noncomputable section

structure ParallelClass {I V : Type} (g : I→V×V) where
  a : V
  b : V
  ne : a≠b
  labels : Finset I
  ends : ∀ i∈labels,g i=(a,b) ∨ g i=(b,a)

namespace ParallelClass
variable {I V : Type} [Fintype I] [Fintype V] {g : I→V×V} (P : ParallelClass g)
def others := (univ : Finset I) \ P.labels
def rest (e : ↥P.others) := g e.val
def Inner := {z : V // z≠P.a ∧ z≠P.b}
instance : Fintype P.Inner := inferInstanceAs (Fintype {z : V // z≠P.a ∧ z≠P.b})
def pole : Bool→V | false => P.a | true => P.b

def encode (v : V) : External P.Inner :=
  if a : v=P.a then .inl false else if b : v=P.b then .inl true else .inr ⟨v,a,b⟩
def decode : External P.Inner→V | .inl b => P.pole b | .inr v => v.val

omit [Fintype I] [Fintype V] in
theorem decode_encode (v) : P.decode (P.encode v)=v := by
  unfold encode; split
  · next h => exact h.symm
  · split
    · next h => exact h.symm
    · rfl

omit [Fintype I] [Fintype V] in
theorem encode_decode (u) : P.encode (P.decode u)=u := by
  rcases u with t|u
  · cases t <;> simp [encode,decode,pole,P.ne.symm]
  · simp [encode,decode,u.property.1,u.property.2]; rfl

def portEquiv : V ≃ External P.Inner := ⟨P.encode,P.decode,P.decode_encode,P.encode_decode⟩
omit [Fintype I] [Fintype V] in
theorem encode_a : P.encode P.a=.inl false := by simp [encode]
omit [Fintype I] [Fintype V] in
theorem encode_b : P.encode P.b=.inl true := by simp [encode,P.ne.symm]

theorem rest_closed (bi : BiconnectedOn g univ univ) :
    BiconnectedOn (markedClosure P.rest P.a P.b) univ univ := by
  intro z
  have old := bi z
  refine ⟨old.1,?_⟩
  intro c ok
  apply old.2 c
  intro e _ ha hb
  by_cases inside : e∈P.labels
  · rcases P.ends e inside with h|h
    · rw [h] at ha hb ⊢; exact ok none (mem_univ _) ha hb
    · rw [h] at ha hb ⊢; exact (ok none (mem_univ _) hb ha).symm
  · exact ok (some ⟨e,mem_sdiff.mpr ⟨mem_univ _,inside⟩⟩) (mem_univ _) ha hb

theorem rest_whole (bi : BiconnectedOn g univ univ) (third : ∃v,v≠P.a ∧ v≠P.b) : Whole P.rest := by
  let h := markedClosure P.rest P.a P.b
  have full : Whole h := by simpa [h,Whole,alive] using P.rest_closed bi none
  have cut (v : V) : VertexConnected h (· ≠ v) (fun _ => True) := by
    simpa [h,alive] using P.rest_closed bi (some v)
  obtain ⟨point,align⟩ := delete_edge h none full cut third
  refine ⟨point,?_⟩
  intro c ok
  exact align c (by rintro (_|e) valid; contradiction; exact ok e trivial)

omit [Fintype I] in
theorem third_of_three (big : 3≤Fintype.card V) : ∃v,v≠P.a ∧ v≠P.b := by
  by_contra! few
  have sub : (univ : Finset V) ⊆ {P.a,P.b} := by
    intro v _; by_cases same : v=P.a
    · exact mem_insert.mpr (Or.inl same)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (few v same)))
  have cap := (card_le_card sub).trans (card_insert_le P.a {P.b})
  simp at cap; omega

end ParallelClass
end
end DistinctCycleLengths.Structure
