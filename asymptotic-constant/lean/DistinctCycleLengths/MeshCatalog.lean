module

public import DistinctCycleLengths.MeshOptimum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi

/-! # The finite table in the length-mesh LP

We enumerate edge-labelled and vertex-labelled multigraphs. Distinct edge
labels allow loops and parallel edges. The maximum is unchanged by repeated
columns with the same rank, edge count and cycle counts: their weights simply
add in every constraint and in the objective. The bounds on the finite label
sets are precisely the edge bound and the connected-graph vertex bound.
-/

@[expose] public section

namespace DistinctCycleLengths.Mesh

open scoped BigOperators

/-- Each actual edge has a separate label and a pair of endpoint labels. -/
abbrev Edges (m n : ℕ) := Fin m → Fin n × Fin n

section Multigraph

variable {m n : ℕ}

def support (G : Edges m n) (S : Finset (Fin m)) : Finset (Fin n) :=
  S.image (fun e => (G e).1) ∪ S.image (fun e => (G e).2)

/-- Cut definition of connectivity on a specified nonempty vertex set.
Only edges with both ends in that set can cross its cuts. -/
def connectedOn (G : Edges m n) (S : Finset (Fin m)) (U : Finset (Fin n)) : Bool :=
  decide (U.Nonempty ∧ ∀ A : Finset (Fin n),
    (U ∩ A).Nonempty → (U \ A).Nonempty →
    ∃ e ∈ S, (G e).1 ∈ U ∧ (G e).2 ∈ U ∧ ((G e).1 ∈ A ↔ (G e).2 ∉ A))

/-- Count the two ends separately, so a loop has degree two at its vertex. -/
def valency (G : Edges m n) (S : Finset (Fin m)) (v : Fin n) : ℕ :=
  ∑ e ∈ S, ((if (G e).1 = v then 1 else 0) + (if (G e).2 = v then 1 else 0))

/-- A cycle as a nonempty connected 2-regular edge set. -/
def isCycleSet (G : Edges m n) (S : Finset (Fin m)) : Bool :=
  connectedOn G S (support G S) && decide (∀ v ∈ support G S, valency G S v = 2)

def cycles (G : Edges m n) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun S => isCycleSet G S)

def cycleCount (G : Edges m n) (j : ℕ) : ℕ :=
  ((cycles G).filter (fun S => S.card = j)).card

/-- A one-loop block, a parallel bundle, or a loopless 2-connected block
on at least three vertices. In the bundle case both labels must be used. -/
def isCyclicBlock (G : Edges m n) : Bool :=
  decide (m = 1 ∧ n = 1) ||
    (decide (∀ e, (G e).1 ≠ (G e).2) &&
    (decide (n = 2 ∧ 2 ≤ m) ||
      (decide (3 ≤ n) && connectedOn G Finset.univ Finset.univ &&
        decide (∀ v : Fin n, connectedOn G Finset.univ (Finset.univ.erase v) = true))))

end Multigraph

/-- A connected multigraph with at most `4k²` edges needs at most `4k²+1`
vertex labels. The edge and vertex counts in these dependent pairs are exact. -/
abbrev BlockCode (k : ℕ) :=
  (m : Fin (4 * k ^ 2 + 1)) × (n : Fin (4 * k ^ 2 + 2)) × Edges m.val n.val

def catalogue (k : ℕ) : Finset (BlockCode k) :=
  Finset.univ.filter (fun c => isCyclicBlock c.2.2 &&
    decide ((cycles c.2.2).card ≤ k ^ 2) &&
    decide (∃ j : Fin (4 * k ^ 2), 0 < cycleCount c.2.2 (j.val + 1)))

abbrev MeshBlock (k : ℕ) := ↥(catalogue k)

def blockRank {k : ℕ} (b : MeshBlock k) := b.val.1.val + 1 - b.val.2.1.val

def blockEdges {k : ℕ} (b : MeshBlock k) := b.val.1.val

def multiplicity {k : ℕ} (b : MeshBlock k) (j : Fin (4 * k ^ 2)) :=
  cycleCount b.val.2.2 (j.val + 1)

theorem catalogue_uses_slot {k : ℕ} (b : MeshBlock k) :
    ∃ j, 0 < multiplicity b j := by
  have hb := b.property
  simpa [catalogue, multiplicity] using (show
    ∃ j : Fin (4 * k ^ 2), 0 < cycleCount b.val.2.2 (j.val + 1) from by
      simp [catalogue] at hb
      exact hb.2)

noncomputable def meshValue (k : ℕ) : ℝ :=
  sSup (objective (@blockRank k) blockEdges k '' feasible multiplicity)

/-- The program for the enumerated cyclic blocks attains its value. -/
theorem meshValue_attained (k : ℕ) :
    ∃ y ∈ feasible (@multiplicity k), objective blockRank blockEdges k y = meshValue k := by
  obtain ⟨y, hy, hm⟩ := exists_maximizer (@multiplicity k)
    catalogue_uses_slot blockRank blockEdges k
  refine ⟨y, hy, ?_⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hm z hz⟩

end DistinctCycleLengths.Mesh
