module

public import DistinctCycleLengths.MeshTransport

/-! The length-one column supplied by a single loop in the enumerated LP. -/

@[expose] public section

namespace DistinctCycleLengths.Mesh

open Finset

def loopEdges : Edges 1 1 := fun _ => (0, 0)

theorem cycles_loop : cycles loopEdges = {Finset.univ} := by decide

theorem count_loop (j : ℕ) : cycleCount loopEdges (j+1) = if j = 0 then 1 else 0 := by
  cases j with
  | zero => decide
  | succ j => simp [cycleCount, cycles_loop, Finset.filter_singleton]

def loopBlock {k : ℕ} (hk : 0 < k) : MeshBlock k := by
  have hk' : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
  have he : 1 < 4*k^2+1 := by omega
  have hv : 1 < 4*k^2+2 := by omega
  let c : BlockCode k := ⟨⟨1, he⟩, ⟨1, hv⟩, loopEdges⟩
  refine ⟨c, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change ((isCyclicBlock loopEdges && decide ((cycles loopEdges).card ≤ k^2)) &&
    decide (∃ j : Fin (4*k^2), 0 < cycleCount loopEdges (j.val+1))) = true
  have ex : ∃ j : Fin (4*k^2), 0 < cycleCount loopEdges (j.val+1) :=
    ⟨⟨0, by omega⟩, by change 0 < cycleCount loopEdges 1; decide⟩
  have hb : isCyclicBlock loopEdges = true := by decide
  simp [hb, cycles_loop, ex, hk']

@[simp] theorem loop_rank {k : ℕ} (hk : 0 < k) : blockRank (loopBlock hk) = 1 := rfl

@[simp] theorem loop_edgeCount {k : ℕ} (hk : 0 < k) : blockEdges (loopBlock hk) = 1 := rfl

@[simp] theorem loop_multiplicity {k : ℕ} (hk : 0 < k) (j : Fin (4*k^2)) :
    multiplicity (loopBlock hk) j = if j.val = 0 then 1 else 0 := count_loop _

end DistinctCycleLengths.Mesh
