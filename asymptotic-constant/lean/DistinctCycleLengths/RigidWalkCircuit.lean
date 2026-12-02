module
public import DistinctCycleLengths.SeedLabels
public import DistinctCycleLengths.RigidMenger
public import DistinctCycleLengths.RigidEdgePairs

/-! The edge set of a Mathlib cycle as an actual circuit on the subtype
of edges of a simple graph, with edge membership preserved. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph Mesh Mesh.Subdivision
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def walkEdges {u v : Fin n} (p : G.Walk u v) : Finset G.edgeSet :=
  univ.filter (fun e => e.val∈p.edges)

@[simp] theorem mem_walkEdges {u v : Fin n} (p : G.Walk u v) (e : G.edgeSet) :
    e∈walkEdges p ↔ e.val∈p.edges := by simp [walkEdges]

theorem cycle_of_walk {v : Fin n} (p : G.Walk v v) (hp : p.IsCycle) :
    Cycle (ends G) (walkEdges p) := by
  have h : p.edges.toFinset∈cycleSets (simpleModel (labelsOf G)) := by
    rw [labels_model];exact (mem_cycleSets _).mpr ⟨_,p,hp,rfl⟩
  obtain ⟨lo,hi⟩ := labels_simple G
  have cyc := sourceLabels_cycle (labelsOf G) lo hi h
  let l := (edgeIndex G).symm
  let v' := Equiv.refl (Fin n)
  have same (x) : x∈(walkEdges p).map l.toEmbedding ↔ x∈sourceLabels (labelsOf G) p.edges.toFinset := by
    obtain ⟨e,rfl⟩ := l.surjective x
    simp [sourceLabels,label_eq,l]
  apply (labelled_cycle l v' (ends G) (walkEdges p)).mp
  change isCycleSet (labelsOf G) ((walkEdges p).map l.toEmbedding)=true
  rw [Finset.ext same]
  exact (mem_filter.mp cyc).2

end DistinctCycleLengths.RigidApex
