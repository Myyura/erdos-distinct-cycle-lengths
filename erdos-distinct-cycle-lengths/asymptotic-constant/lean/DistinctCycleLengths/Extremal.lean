module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Real.Sqrt

/-! Finite simple graphs and the two extremal quantities in Theorem 1.1. -/
@[expose] public section

namespace DistinctCycleLengths

open SimpleGraph

/-- Cycles are compared as sets of unoriented edges. -/
def DistinctLengths {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃v w : V⦄ (p : G.Walk v v) (q : G.Walk w w),
    p.IsCycle → q.IsCycle → p.length = q.length → p.edgeSet = q.edgeSet

theorem distinctLengths_of_acyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) :
    DistinctLengths G := fun _ _ p _ hp => (h p hp).elim

theorem distinctLengths_mono {V : Type*} {G H : SimpleGraph V}
    (sub : H ≤ G) (h : DistinctLengths G) : DistinctLengths H := by
  intro v w p q hp hq eqLen
  simpa using h (p.mapLe sub) (q.mapLe sub) (hp.mapLe sub) (hq.mapLe sub) (by simpa)

/-- A bridge joining components creates no new cycle. -/
theorem distinctLengths_join {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : ¬ G.Reachable u v) (h : DistinctLengths G) :
    DistinctLengths (G ⊔ edge u v) := by
  have bridge := isBridge_sup_edge.mpr (IsBridge.of_not_reachable huv)
  have keep {w : V} (p : (G ⊔ edge u v).Walk w w) (hp : p.IsCycle) :
      ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have mem := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at mem
    refine mem.elim id (fun hnew => ?_)
    have eq : e = s(u,v) := (edgeSet_edge .. ▸ hnew).1
    subst e
    exact (bridge.notMem_edges_of_isCycle hp he).elim
  intro x y p q hp hq eqLen
  simpa using h (p.transfer G (keep p hp)) (q.transfer G (keep q hq))
    (hp.transfer _) (hq.transfer _) (by simpa)

/-- The finite set of admissible graphs at order n. -/
noncomputable def admissible (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical exact Finset.univ.filter DistinctLengths

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact G.edgeFinset.card

noncomputable def extremalEdges (n : ℕ) : ℕ := (admissible n).sup edgeCount

theorem edgeCount_le_extremalEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : DistinctLengths G) : edgeCount G ≤ extremalEdges n := by
  classical
  exact Finset.le_sup (f := edgeCount) (by simpa [admissible] using h)

theorem extremal_attained (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), DistinctLengths G ∧ edgeCount G = extremalEdges n := by
  classical
  have ex : (admissible n).Nonempty :=
    ⟨⊥, by simpa [admissible] using distinctLengths_of_acyclic (isAcyclic_bot (V := Fin n))⟩
  obtain ⟨G, hG, he⟩ := Finset.exists_mem_eq_sup _ ex edgeCount
  exact ⟨G, by simpa [admissible] using hG, he.symm⟩

theorem edgeCount_strictMono {n : ℕ} : StrictMono (@edgeCount n) := by
  classical
  intro G H h
  exact Finset.card_lt_card (edgeFinset_strict_mono h)

theorem extremal_connected {n : ℕ} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)}
    (h : DistinctLengths G) (hmax : edgeCount G = extremalEdges n) : G.Connected := by
  classical
  constructor
  intro u v
  by_contra hn
  have hlt : G < G ⊔ edge u v := by
    apply lt_of_le_of_ne le_sup_left
    intro eq
    have he : edge u v ≤ G := eq ▸ le_sup_right
    rcases (SimpleGraph.edge_le_iff (G := G)).mp he with huv | hadj
    · exact hn (huv ▸ Reachable.refl _)
    · exact hn hadj.reachable
  have hcard : edgeCount G < edgeCount (G ⊔ edge u v) := edgeCount_strictMono hlt
  have hle := edgeCount_le_extremalEdges (distinctLengths_join hn h)

  omega

/-- Rank at a connected nonempty order, with addition before natural subtraction. -/
noncomputable def rank {n : ℕ} (G : SimpleGraph (Fin n)) := edgeCount G + 1 - n

noncomputable def seedRatios : Set ℝ :=
  {s | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ DistinctLengths G ∧
    0 < edgeCount G ∧ s = (rank G : ℝ) / Real.sqrt (edgeCount G)}

noncomputable def sharpCoefficient : ℝ := sSup seedRatios

noncomputable def surplus (n : ℕ) : ℝ :=
  ((extremalEdges n : ℝ) - n) / Real.sqrt n

end DistinctCycleLengths
