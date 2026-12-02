module
public import DistinctCycleLengths.NetworkLiftCount

/-! Direct comparison between marked skeleton cycles and the paths of a
rooted network after independently expanding its unmarked edges. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset Mesh Mesh.EarCount Mesh.Subdivision TwoTrees
open scoped Classical
variable {m n : ℕ} (G : Edges m n) (u v : Fin n)

def markedRoot (R : Finset (Fin m)) := (allCycles (addClosingEdge G u v)).filter
  (fun C => (0:Fin (m+1)) ∈ C ∧ ∀ e ∈ R,e.succ ∈ C)

/-- Keeping an arbitrary prescribed set of real edges, removing the mark
maps marked cycles injectively into terminal paths using those edges. -/
theorem root_paths (R : Finset (Fin m)) (ne : u ≠ v) :
    (markedRoot G u v R).card ≤ ((allPaths G u v).filter (R ⊆ ·)).card := by
  classical
  have valid (z : ↥(markedRoot G u v R)) : removeClosingEdge z.val ∈ (allPaths G u v).filter (R ⊆ ·) := by
    obtain ⟨cyc,zero,req⟩ := mem_filter.mp z.property
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · apply openPath_of_closed_cycle G u v ne
      rw [close_remove zero]
      exact (mem_filter.mp cyc).2
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _,req e he⟩
  let f (z : ↥(markedRoot G u v R)) : ↥((allPaths G u v).filter (R ⊆ ·)) := ⟨_,valid z⟩
  have fi : Function.Injective f := by
    intro p q eq
    have same := congrArg (fun z : ↥((allPaths G u v).filter (R ⊆ ·)) => closePath z.val) eq
    change closePath (removeClosingEdge p.val) = closePath (removeClosingEdge q.val) at same
    rw [close_remove (mem_filter.mp p.property).2.1,close_remove (mem_filter.mp q.property).2.1] at same
    exact Subtype.ext same
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f fi

variable {B W : Fin m → Type*} [∀ i,Fintype (B i)] [∀ i,DecidableEq (W i)]
variable (N : (i : Fin m) → B i → External (W i) × External (W i))

theorem root_node_path_count (ne : u ≠ v) (w : Fin m → ℕ)
    (h : ∀ i,w i+1 ≤ (terminalPaths N i).card) :
    (markedRoot G u v ∅).card + ∑ i,(markedRoot G u v {i}).card*w i ≤
    (allPaths (expand G N) (.inl u) (.inl v)).card := by
  refine (Nat.add_le_add ?_ (sum_le_sum fun i _ => Nat.mul_le_mul_right (w i) ?_)).trans
    (count_open_first_variations G N u v w h)
  · simpa using root_paths G u v ∅ ne
  · simpa [singleton_subset_iff] using root_paths G u v {i} ne

end DistinctCycleLengths.RigidApex
