module
public import DistinctCycleLengths.StationPathCount
public import DistinctCycleLengths.StructureCostTail
public import DistinctCycleLengths.MetricFamilyOperations

/-! Finite metric families decorated by the actual tree, hub, and private
two-terminal networks from Lemmas 4.6 and 4.9. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount MetricFamily MeasureTheory TwoTrees
open scoped Classical

structure TreeRow {m n : ℕ} (G : Edges m n) where
  treeEdges : ℕ
  treeVertices : ℕ
  stationCount : ℕ
  privateEdges : Fin stationCount → ℕ
  privateVertices : Fin stationCount → ℕ
  tree : Edges treeEdges treeVertices
  site : Fin stationCount → Fin treeVertices
  station : (i : Fin stationCount) → Fin (privateEdges i) →
    External (Fin (privateVertices i)) × External (Fin (privateVertices i))
  root : Fin treeVertices
  connected : VertexConnected tree (fun _ => True) (fun _ => True)
  forest : Forest tree
  treeSize : treeEdges+1=treeVertices
  networkConnected : ∀ i, VertexConnected (station i) (fun _ => True) (fun _ => True)
  edge : OutE (Fin treeEdges) (fun i => Fin (privateEdges i)) ≃ Fin m
  vertex : OutV (Fin treeVertices) (fun i => Fin (privateVertices i)) ≃ Fin n
  incidence : ∀ e, G (edge e) =
    onEnds vertex (collapsed tree site station e)

inductive Row {m n : ℕ} (G : Edges m n) where
  | background (cyclic : isCyclicBlock G=true)
  | stations (model : TreeRow G)

structure Decoration {I : Type*} (F : MetricFamily I) where
  row : ∀ i, Row (F.graph i)

/-- The two terminals are present in addition to the private vertices. -/
def TreeRow.stationRank {m n : ℕ} {G : Edges m n} (s : TreeRow G) (i : Fin s.stationCount) :=
  s.privateEdges i+1-(s.privateVertices i+2)

def Row.rankTail {m n : ℕ} {G : Edges m n} (r : Row G) (h : ℕ) : ℕ := match r with
  | .background _ => 0
  | .stations s => ∑ j, if h<s.stationRank j then s.stationRank j else 0

noncomputable def Row.backgroundCost {m n : ℕ} {G : Edges m n} (r : Row G) (h : ℕ)
    (μ : Measure (Fin m → ℝ)) : ℝ := match r with
  | .background _ => if h < (cycles G).card then
      ∫ x in {x | lengthOn univ x ≤ 2*((m+1-n:ℕ):ℝ)}, lengthOn univ x ∂μ else 0
  | .stations _ => 0

namespace Decoration
variable {I J : Type*} {F : MetricFamily I} {G : MetricFamily J}

noncomputable def stationTail [Fintype I] (p : Decoration F) (h : ℕ) : ℝ :=
  ∑ i, ((p.row i).rankTail h:ℝ)*(F.law i).real Set.univ
noncomputable def backgroundTail [Fintype I] (p : Decoration F) (h : ℕ) : ℝ :=
  ∑ i, (p.row i).backgroundCost h (F.law i)

def join (p : Decoration F) (q : Decoration G) : Decoration (F.join G) where
  row | .inl i => p.row i | .inr j => q.row j

theorem join_tails [Fintype I] [Fintype J] (p : Decoration F) (q : Decoration G) (h : ℕ) :
    (p.join q).stationTail h = p.stationTail h + q.stationTail h ∧
    (p.join q).backgroundTail h = p.backgroundTail h + q.backgroundTail h :=
  ⟨Fintype.sum_sum_type ..,Fintype.sum_sum_type ..⟩

def reindex (p : Decoration F) (e : J ≃ I) : Decoration (F.reindex e) := ⟨fun j => p.row (e j)⟩

theorem reindex_tails [Fintype I] [Fintype J] (p : Decoration F) (e : J ≃ I) (h : ℕ) :
    (p.reindex e).stationTail h = p.stationTail h ∧
    (p.reindex e).backgroundTail h = p.backgroundTail h :=
  ⟨e.sum_comp (fun i => ((p.row i).rankTail h:ℝ)*(F.law i).real Set.univ),
   e.sum_comp (fun i => (p.row i).backgroundCost h (F.law i))⟩

end Decoration
end DistinctCycleLengths.Stations
