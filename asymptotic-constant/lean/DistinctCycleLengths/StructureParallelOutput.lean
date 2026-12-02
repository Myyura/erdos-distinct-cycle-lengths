module
public import DistinctCycleLengths.StructureParallelStation

/-! The complete parallel-centroid output is a single embedded tree
with stations, carrying all the original edges. -/
@[expose] public section
namespace DistinctCycleLengths.Structure.ParallelPresentation
open Finset TwoTrees RigidApex Mesh Mesh.Subdivision Mesh.EarCount Stations
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} {G : Edges m n} (p : ParallelPresentation G)

def treeLabels := labelled_tree_row pointTree (fun _ : p.J => ()) p.aligned point_whole (by simp) (fun i => (p.alignedIso i).whole (p.whole i))

def embedded (conn : Whole G) : EmbeddedTree G := by
  let l := p.treeLabels
  let E := p.asCollapsed.trans p.iso
  exact l.embed (E.symm.whole conn) E.edge.toEmbedding E.vertex.toEmbedding (fun e => Or.inl (E.incidence e))
    (fun i e => (p.reorient i).injective.ne (p.noloop i e)) p.aligned_closed

theorem output_bounds (big : 3≤m+1-n) (conn : Whole G) {κ : ℝ} (quad : ((cycles G).card:ℝ) ≤ κ*((m+1-n:ℕ):ℝ)^2) :
    let t := p.embedded conn
    t.m=m ∧ t.n=n ∧ ((∑i,(terminalPaths t.row.station i).card:ℕ):ℝ) ≤ 4*κ*((m+1-n:ℕ):ℝ) ∧
      ∀i,2*t.row.stationRank i ≤ (m+1-n)-1 := by
  let l := p.treeLabels
  let E := l.iso.symm.trans (p.asCollapsed.trans p.iso)
  have mEq := Fintype.card_congr E.edge
  have nEq := Fintype.card_congr E.vertex
  simp only [Fintype.card_fin] at mEq nEq
  refine ⟨mEq,nEq,?_,?_⟩
  · have sums : (∑i,(terminalPaths l.row.station i).card)=∑i,(terminalPaths p.net i).card := by
      simp_rw [l.path_count,p.aligned_paths]
      exact l.index.sum_comp (fun j => (terminalPaths p.net j).card)
    change ((∑i,(terminalPaths l.row.station i).card:ℕ):ℝ)≤_
    rw [sums]
    exact p.path_linear big quad
  · change ∀ i : Fin l.row.stationCount,2*l.row.stationRank i ≤ _
    intro i
    rw [l.station_rank]
    have h := p.balanced (l.index i)
    rw [labelled_source_rank big,←netrank_nat (p.net (l.index i)) (p.whole _)] at h
    omega

end
end DistinctCycleLengths.Structure.ParallelPresentation
