module

public import DistinctCycleLengths.MeshCatalog
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Replacing each labelled edge with its own path of positive integer length. -/

@[expose] public section
namespace DistinctCycleLengths.Mesh.Subdivision

variable {E V : Type*}


abbrev Seg (d : E → ℕ) := (e : E) × Fin (d e + 1)
abbrev Node (V : Type*) (d : E → ℕ) := V ⊕ ((e : E) × Fin (d e))

/-- Edge e is replaced by d(e)+1 segments in order; its d(e) internal
vertices are private even when e is a loop. -/
def segments (G : E → V × V) (d : E → ℕ) : Seg d → Node V d × Node V d :=
  fun ⟨e,i⟩ =>
    (Fin.cases (.inl (G e).1) (fun j => .inr ⟨e,j⟩) i,
     Fin.lastCases (.inl (G e).2) (fun j => .inr ⟨e,j⟩) i)

def lift (d : E → ℕ) (T : Finset E) : Finset (Seg d) := T.sigma (fun _ => Finset.univ)

@[simp] theorem mem_lift (d : E → ℕ) (T : Finset E) (s : Seg d) : s ∈ lift d T ↔ s.1 ∈ T := by
  simp [lift]

theorem lift_card (d : E → ℕ) (T : Finset E) : (lift d T).card = ∑ e ∈ T, (d e + 1) := by
  simp [lift, Finset.card_sigma]

variable [DecidableEq V]

def degree (G : E → V × V) (T : Finset E) (v : V) : ℕ :=
  ∑ e ∈ T, ((if (G e).1 = v then 1 else 0) + (if (G e).2 = v then 1 else 0))

/-- A nonempty edge-induced graph is connected precisely when all of
its edges have the same colour in every monochromatic-edge colouring. -/
def ColorConnected (G : E → V × V) (T : Finset E) : Prop :=
  T.Nonempty ∧ ∀ c : V → Bool, (∀ e ∈ T, c (G e).1 = c (G e).2) →
    ∀ e ∈ T, ∀ f ∈ T, c (G e).1 = c (G f).1

def Cycle (G : E → V × V) (T : Finset E) : Prop :=
  ColorConnected G T ∧ ∀ v, degree G T v = 0 ∨ degree G T v = 2

end DistinctCycleLengths.Mesh.Subdivision
