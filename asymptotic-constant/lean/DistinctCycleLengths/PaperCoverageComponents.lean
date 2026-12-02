module
public import DistinctCycleLengths.CutoffPartLift
public import DistinctCycleLengths.CutoffPartRank
public import DistinctCycleLengths.CutoffCycleInjection
public import DistinctCycleLengths.MetricTreePrice

/-! The Euler rank and cycle prices of an arbitrary labelled multigraph.
Disconnected inputs can include components consisting of a single isolated
vertex. No component list is required. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision BlockSplit TwoTrees Structure MetricFamily TreeBound
open scoped Classical BigOperators
variable {m n : ℕ} (G : Edges m n)

def entirePart : Part G := ⟨univ,univ,fun _ _ => ⟨mem_univ _,mem_univ _⟩⟩

def allBlocks := partPieces (entirePart G)

def eulerRank := m + Nat.card (Components G) - n

theorem allBlocks_spec : Separate G (allBlocks G) ∧ ∑ p∈allBlocks G,pieceRank G p = eulerRank G := by
  obtain ⟨dis,_,eq⟩ := partPieces_spec (entirePart G)
  have same : Nat.card (Components (entirePart G).ends) = Nat.card (Components G) := by
    apply Nat.card_congr
    let e : ↥(entirePart G).edges ≃ Fin m := ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
    let v : ↥(entirePart G).verts ≃ Fin n := ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
    exact (components_transport (entirePart G).ends G e v (fun _ => rfl)).some
  change (∑ p∈allBlocks G,(pieceRank G p:ℤ)) = _ at eq
  rw [← Nat.cast_sum,Part.rank,Part.cc,same] at eq
  change _ = ((univ : Finset (Fin m)).card:ℤ) - (univ : Finset (Fin n)).card + (Nat.card (Components G):ℤ) at eq
  simp only [card_univ,Fintype.card_fin] at eq
  refine ⟨dis,?_⟩
  unfold eulerRank
  omega

theorem sums_on_blocks (f : ↥(cycles G) → ℝ) (pos : ∀s,0≤f s) :
    ∑ p : ↥(allBlocks G), ∑ s : ↥(cycles (encoded G p.val.property.2.1)), f (cycleSource G ⟨p,s⟩)
      ≤ ∑ s, f s := by
  let e : RetainedCycle G (allBlocks G) ↪ ↥(cycles G) :=
    ⟨cycleSource G,(sample_cycle_injection G (allBlocks_spec G).1).1⟩
  rw [← Fintype.sum_sigma']
  change (∑ t, f (e t)) ≤ _
  rw [← sum_map (f:=f) univ e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => pos x)

/-- The pointwise assertion of Corollary 5.3 on the supplied graph itself. -/
theorem metric_price_all (x : Fin m→ℝ) (hx : ∀e,0≤x e) :
    2*(eulerRank G:ℝ) - ∑ e,x e ≤ ∑ s∈cycles G,treePrice (lengthOn s x) := by
  let P := allBlocks G
  let f (s : ↥(cycles G)) := treePrice (lengthOn s.val x)
  have bound (p : ↥P) :
      2*(pieceRank G p.val:ℝ) - pieceCost G x p.val ≤
        ∑ s : ↥(cycles (encoded G p.val.property.2.1)),f (cycleSource G ⟨p,s⟩) := by
    have h := metric_tree_price (encoded G p.val.property.2.1)
      ((cut_iff_vertex _ _).mpr (by simpa using EarCount.block_connected (encoded_block G p.val.property.2.1 p.val.property.2.2))) (lengths G p.val x) (fun e => hx _)
    rw [← restricted_cost G p.val x]
    apply h.trans_eq
    rw [← sum_coe_sort]
    exact sum_congr rfl fun s _ => congrArg treePrice (restricted_length G p.val s.val x)
  have sum := (sum_le_sum (s:=univ) (fun p _ => bound p)).trans (sums_on_blocks G f fun _ => treePrice_nonneg _)
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_coe_sort,sum_coe_sort,(allBlocks_spec G).2] at sum
  have cost := cost_bound G P (allBlocks_spec G).1 univ (fun _ _ => subset_univ _) x hx
  rw [← sum_coe_sort (cycles G)]
  exact (sub_le_sub_left cost _).trans sum

end DistinctCycleLengths.Mesh.Cutoff
