module

public import DistinctCycleLengths.MeshParity
public import DistinctCycleLengths.MeshSubdivisionBlock

/-! Joining two specified incident edges by a parity chain avoiding their common vertex. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision
open scoped symmDiff Classical

variable {m n : ℕ}

private def delta (a v : Fin n) : ZMod 2 := if a = v then 1 else 0

private theorem boundary_single (G : Edges m n) (e : Fin m) (w : Fin n) :
    boundary G {e} w = delta (G e).1 w + delta (G e).2 w := by
  simp [boundary,degree,delta]

private def incident (G : Edges m n) (e : Fin m) (v : Fin n) : Prop :=
  (G e).1 = v ∨ (G e).2 = v

private theorem parity_path {G : Edges m n} {v a b : Fin n} (ha : a ≠ v) (hb : b ≠ v)
    (conn : VertexConnected G (· ≠ v) (fun _ => True)) :
    ∃ s : Finset (Fin m), (∀ e ∈ s, ¬incident G e v) ∧
      ∀ w, boundary G s w = delta a w + delta b w := by
  classical
  let reach (u : Fin n) := ∃ s : Finset (Fin m), (∀ e ∈ s, ¬incident G e v) ∧
      ∀ w, boundary G s w = delta a w + delta u w
  have base : reach a := ⟨∅,by simp, fun w => by simp [boundary,degree,ZModModule.add_self]⟩
  have push (e : Fin m) {x y : Fin n} (hn : ¬incident G e v)
      (ends : ∀ w, boundary G {e} w = delta x w + delta y w) (hx : reach x) : reach y := by
    obtain ⟨s,hs,hpar⟩ := hx
    refine ⟨s ∆ {e},?_,?_⟩
    · intro f hf
      rcases mem_symmDiff.mp hf with h|h
      · exact hs f h.1
      · simpa only [mem_singleton.mp h.1] using hn
    · intro w
      rw [boundary_symmetric_difference,hpar,ends]
      calc
        delta a w + delta x w + (delta x w + delta y w) =
          delta a w + (delta x w + delta x w) + delta y w := by ac_rfl
        _ = _ := by rw [ZModModule.add_self,add_zero]
  have same := conn.2 (fun u => decide (reach u)) (fun e _ h₁ h₂ => by
    have h : ¬incident G e v := by simp [incident,h₁,h₂]
    apply decide_eq_decide.mpr
    exact ⟨push e h (boundary_single G e), push e h (fun w => by rw [boundary_single,add_comm])⟩)
    a ha b hb
  simpa [base] using same.symm

private def other (G : Edges m n) (e : Fin m) (v : Fin n) :=
  if (G e).1 = v then (G e).2 else (G e).1

/-- Prescribe precisely two of the edges of a block incident with v.
A parity path between their other endpoints lies completely outside v. -/
theorem prescribe_incident_pair {G : Edges m n} {e f : Fin m} {v : Fin n}
    (he : (G e).1 = v ∨ (G e).2 = v) (hf : (G f).1 = v ∨ (G f).2 = v)
    (hne : e ≠ f) (ne₁ : (G e).1 ≠ (G e).2) (ne₂ : (G f).1 ≠ (G f).2)
    (conn : VertexConnected G (· ≠ v) (fun _ => True)) :
    ∃ s : Finset (Fin m), EvenEdges G s ∧
      ∀ g, ((G g).1 = v ∨ (G g).2 = v) → (g ∈ s ↔ g = e ∨ g = f) := by
  classical
  have spec (g : Fin m) (hi : incident G g v) (hl : (G g).1 ≠ (G g).2) :
      other G g v ≠ v ∧ ∀ w, boundary G {g} w = delta v w + delta (other G g v) w := by
    rcases hi with h|h
    · simpa [other,h,boundary_single] using (show (G g).2 ≠ v by simpa [← h] using Ne.symm hl)
    · have hn : (G g).1 ≠ v := h ▸ hl
      simp [other,hn,h,boundary_single,add_comm]
  obtain ⟨ha,ba⟩ := spec e he ne₁
  obtain ⟨hb,bb⟩ := spec f hf ne₂
  obtain ⟨T,avoid,bd⟩ := parity_path ha hb conn
  refine ⟨T ∆ {e} ∆ {f},?_,?_⟩
  · intro w
    rw [boundary_symmetric_difference,boundary_symmetric_difference,bd,ba,bb]
    calc
      _ = (delta v w + delta v w) + (delta (other G e v) w + delta (other G e v) w) +
        (delta (other G f v) w + delta (other G f v) w) := by ac_rfl
      _ = 0 := by simp [ZModModule.add_self]
  · intro g hg
    have ht : g ∉ T := fun h => avoid g h hg
    by_cases h₁ : g = e <;> by_cases h₂ : g = f <;> simp_all [Finset.mem_symmDiff]

theorem local_pair {G : Edges m n} (h : isCyclicBlock G = true) {e f : Fin m} {v : Fin n}
    (hne : e ≠ f) (he : (G e).1 = v ∨ (G e).2 = v) (hf : (G f).1 = v ∨ (G f).2 = v) :
    ∃ s : Finset (Fin m), EvenEdges G s ∧
      ∀ g, ((G g).1 = v ∨ (G g).2 = v) → (g ∈ s ↔ g = e ∨ g = f) := by
  simp only [isCyclicBlock,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨rfl,-⟩ | ⟨hl,h⟩
  · exact (hne (Subsingleton.elim _ _)).elim
  apply prescribe_incident_pair he hf hne (hl e) (hl f)
  rcases h with ⟨rfl,-⟩ | ⟨-,hc⟩
  · refine ⟨⟨1-v,by fin_cases v <;> decide⟩,?_⟩
    intro c _ u hu w hw
    fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all
  · simpa using (cut_iff_vertex G _).mp (hc v)

end DistinctCycleLengths.Mesh.EarCount
