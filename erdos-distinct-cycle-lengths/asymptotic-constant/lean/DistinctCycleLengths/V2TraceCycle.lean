module
public import DistinctCycleLengths.MeshSubdivisionRows

/-! A connectedness witness for a cycle edge set. The listed steps walk
through its support; the degrees and incident edge labels are checked. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh
open Finset

def traceVisits {m n} (G : Edges m n) (S : Finset (Fin m))
    (v : Fin n) (steps : List (Fin m × Fin n)) : Bool :=
  match steps with
  | [] => true
  | (e,w)::ss => decide (e∈S ∧ (G e=(v,w) ∨ G e=(w,v))) && traceVisits G S w ss

def cycleTrace {m n} (G : Edges m n) (S : Finset (Fin m))
    (v : Fin n) (steps : List (Fin m × Fin n)) : Bool :=
  traceVisits G S v steps && decide (support G S = insert v (steps.map Prod.snd).toFinset ∧
    ∀ w ∈ support G S, valency G S w = 2)

private theorem trace_constant {m n} {G : Edges m n} {S : Finset (Fin m)} {A : Finset (Fin n)}
    (same : ∀ e∈S, (G e).1∈A ↔ (G e).2∈A) (ss : List (Fin m × Fin n)) (v : Fin n)
    (ok : traceVisits G S v ss = true) : ∀ w∈ss.map Prod.snd, w∈A ↔ v∈A := by
  induction ss generalizing v with
  | nil => simp
  | cons step ss ih =>
    obtain ⟨e,w⟩ := step
    simp only [traceVisits,Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq : w∈A ↔ v∈A := by
      rcases ok.1.2 with h|h
      · simpa only [h] using (same e ok.1.1).symm
      · simpa only [h] using (same e ok.1.1)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact eq
    · exact (ih w ok.2 u hu).trans eq

theorem cycleTrace_sound {m n} {G : Edges m n} {S : Finset (Fin m)}
    {v : Fin n} {ss : List (Fin m × Fin n)} (ok : cycleTrace G S v ss = true) :
    S ∈ cycles G := by
  simp only [cycleTrace,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [cycles,mem_filter,mem_univ,true_and,isCycleSet,Bool.and_eq_true,
    connectedOn,decide_eq_true_eq]
  refine ⟨⟨⟨v,ok.2.1 ▸ mem_insert_self ..⟩,?_⟩,ok.2.2⟩
  intro A left right
  by_contra none
  have same : ∀ e∈S, (G e).1∈A ↔ (G e).2∈A := by
    intro e he
    have l : (G e).1 ∈ support G S := mem_union_left _ (mem_image_of_mem _ he)
    have r : (G e).2 ∈ support G S := mem_union_right _ (mem_image_of_mem _ he)
    by_contra h
    exact none ⟨e,he,l,r,by tauto⟩
  have all (u : Fin n) (hu : u ∈ support G S) : u∈A ↔ v∈A := by
    rw [ok.2.1,mem_insert, List.mem_toFinset] at hu
    rcases hu with rfl|hu
    · rfl
    · exact trace_constant same ss v ok.1 u hu
  obtain ⟨z,hz⟩ := left
  obtain ⟨x,hx⟩ := right
  have hz' := mem_inter.mp hz
  have hx' := mem_sdiff.mp hx
  exact hx'.2 ((all x hx'.1).mpr ((all z hz'.1).mp hz'.2))

end DistinctCycleLengths.Mesh
