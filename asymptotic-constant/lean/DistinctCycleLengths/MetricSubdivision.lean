module

public import DistinctCycleLengths.MetricGraphModel

/-! Two or more private interior vertices on every original edge give a
simple graph, including when the original graph has loops or parallel edges. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Subdivision
open SimpleGraph Finset
open scoped Classical

variable {E V : Type*} (G : E → V × V) (d : E → ℕ)

private theorem two_steps_distinct (e : E) (hd : 2 ≤ d e) (j : Fin (d e)) :
    point G d e j.val ≠ point G d e (j.val+2) := by
  have hj := j.isLt
  by_cases h₀ : j.val = 0
  · simp [point,h₀,hd]
  · simp only [point, dite_eq_right h₀, dite_eq_left (by omega : j.val ≤ d e),
      show j.val + 2 ≠ 0 by omega, dite_false]
    split
    · intro hh
      have := congrArg (fun z : (a:E) × Fin (d a) => z.2.val) (Sum.inr.inj hh)
      dsimp at this
      omega
    · simp

theorem segments_injective (hd : ∀ e, 2 ≤ d e) : Function.Injective (edgeLabel (segments G d)) := by
  rintro ⟨e,i⟩ t h
  rcases Sym2.eq_iff.mp h with ⟨hs,ht⟩|⟨hs,ht⟩
  · cases i using Fin.cases with
    | zero =>
      let j : Fin (d e) := ⟨0,by have := hd e; omega⟩
      have hEnd : (segments G d (⟨e,0⟩ : Seg d)).2 = .inr ⟨e,j⟩ :=
        (end_internal ..).mpr rfl
      exact ((end_internal ..).mp (ht.symm.trans hEnd)).symm
    | succ j =>
      have hStart : (segments G d ⟨e,j.succ⟩).1 = .inr ⟨e,j⟩ := (start_internal ..).mpr rfl
      exact ((start_internal ..).mp (hs.symm.trans hStart)).symm
  · cases i using Fin.cases with
    | zero =>
      let j : Fin (d e) := ⟨0,by have := hd e; omega⟩
      have hEnd : (segments G d (⟨e,0⟩ : Seg d)).2 = .inr ⟨e,j⟩ := (end_internal ..).mpr rfl
      obtain rfl := (start_internal ..).mp (ht.symm.trans hEnd)
      rw [left_point,right_point] at hs
      exact (two_steps_distinct G d e (hd e) j hs).elim
    | succ j =>
      have hStart : (segments G d ⟨e,j.succ⟩).1 = .inr ⟨e,j⟩ := (start_internal ..).mpr rfl
      obtain rfl := (end_internal ..).mp (hs.symm.trans hStart)
      rw [right_point,left_point] at ht
      exact (two_steps_distinct G d e (hd e) j ht.symm).elim

variable {m n : ℕ}

theorem unitGraph_simple (G : Edges m n) (d : Fin m → ℕ) (hd : ∀ e, 2 ≤ d e) :
    (∀ e, (unitGraph G d e).1 ≠ (unitGraph G d e).2) ∧ Function.Injective (edgeLabel (unitGraph G d)) := by
  let i := Fintype.equivFin (Seg d)
  let j := Fintype.equivFin (Node (Fin n) d)
  have val (s) : unitGraph G d (i s) = (j (segments G d s).1,j (segments G d s).2) :=
    labelled_apply i j _ s
  refine ⟨?_,?_⟩
  · intro a
    obtain ⟨e,rfl⟩ := i.surjective a
    rw [val]
    exact fun h => subdivided_edges_no_loops G d (fun e => (by have := hd e; omega)) e (j.injective h)
  · intro a b eq
    obtain ⟨s,rfl⟩ := i.surjective a
    obtain ⟨t,rfl⟩ := i.surjective b
    apply congrArg i
    apply segments_injective G d hd
    simp only [edgeLabel,val,Equiv.apply_eq_iff_eq,Sym2.eq_iff] at eq ⊢
    exact eq

theorem unitGraph_connected (G : Edges m n) (d : Fin m → ℕ)
    (h : connectedOn G univ univ = true) : (simpleModel (unitGraph G d)).Connected := by
  apply model_connected
  have h₀ : VertexConnected G (fun _ => True) (fun _ => True) := by simpa using (cut_iff_vertex G _).mp h
  have h₁ := full_subdivision G d h₀
  have h₂ : connectedOn (unitGraph G d) univ univ = true :=
    (cut_relabel _ _ _ _).mpr (by simpa using h₁)
  simpa using (cut_iff_vertex _ _).mp h₂

end DistinctCycleLengths.Mesh.Subdivision
