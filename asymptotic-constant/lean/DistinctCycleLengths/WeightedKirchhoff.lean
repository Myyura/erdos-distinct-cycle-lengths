module

public import DistinctCycleLengths.Vendor.Kirchhoff
public import DistinctCycleLengths.FundamentalCycles
public import Mathlib.Analysis.Matrix.PosDef

/-! # Weighted matrix-tree identity for the paper's spanning trees

Apply Cauchy–Binet after multiplying each column of the reduced incidence
matrix by its edge weight. Its maximal minors have squared determinant one
precisely on spanning trees. -/

@[expose] public section
namespace DistinctCycleLengths.SpanningTree

open SimpleGraph Finset Matrix
open scoped Classical Matrix
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n)

private theorem tree_size {T} (hT : T ∈ trees G) :
    T.card = Fintype.card {v : Fin n // v ≠ root} := by
  obtain ⟨hTG, ht⟩ := (tree_mem G).mp hT
  have h := ht.card_edgeFinset
  rw [edges_graphOf G hTG] at h
  have h' := SimpleGraph.card_ne_root_add_one root
  omega

/-- Edge-weighted Gram matrix with one vertex row removed. -/
def treeMatrix (w : Edge n → ℝ) : Matrix {v : Fin n // v ≠ root} {v : Fin n // v ≠ root} ℝ :=
  let N := G.reducedIncMatrix ℝ root
  (N * diagonal w) * Nᵀ

theorem det_treeMatrix (w : Edge n → ℝ) :
    (treeMatrix G root w).det = ∑ T ∈ trees G, ∏ e ∈ T, w e := by
  let R := {v : Fin n // v ≠ root}
  let N := G.reducedIncMatrix ℝ root
  let Size := {S : Finset (Edge n) // S.card = Fintype.card R}
  let rows := (Fintype.equivFin R).symm
  let cols (S : Size) := S.1.orderEmbOfFin S.2
  have summand (S : Size) :
      ((N * diagonal w).submatrix rows (cols S)).det * (Nᵀ.submatrix (cols S) rows).det =
      if S.val ∈ trees G then ∏ e ∈ S.val, w e else 0 := by
    let M := N.submatrix rows (cols S)
    have scale : (N * diagonal w).submatrix rows (cols S) =
        Matrix.of (fun i j => w (cols S j) * M i j) := by
      ext i j; simp [M,mul_comm]
    have ht : Nᵀ.submatrix (cols S) rows = Mᵀ := by rfl
    have prodCols : (∏ i, w (cols S i)) = ∏ e ∈ S.val, w e := by
      exact ((S.val.orderIsoOfFin S.property).toEquiv.prod_comp (fun e : S.val => w e.val)).trans
        (Finset.prod_coe_sort S.val w)
    rw [scale, Matrix.det_mul_row, prodCols, ht, Matrix.det_transpose, mul_assoc, ← sq]
    have minor := SimpleGraph.sq_det_minor_eq_ite ℝ G root S.val S.property
    change M.det^2 = _ at minor
    rw [minor]
    split_ifs with hc htree htree
    · simp
    · exfalso; apply htree
      apply (tree_mem G).mpr
      exact ⟨fun e h => mem_edgeFinset.mpr (hc.1 h),
        (SimpleGraph.connected_fromEdgeSet_iff_isTree G root S.val S.property hc.1).mp hc.2⟩
    · exfalso
      obtain ⟨hSG,hTR⟩ := (tree_mem G).mp htree
      exact hc ⟨fun e h => mem_edgeFinset.mp (hSG h),hTR.connected⟩
    · simp
  unfold treeMatrix
  rw [Matrix.det_mul_cauchyBinet]
  change (∑ S : Size, ((N * diagonal w).submatrix rows (cols S)).det *
    (Nᵀ.submatrix (cols S) rows).det) = _
  simp_rw [summand]
  rw [← sum_filter]
  apply sum_bij (fun S _ => S.val)
  · intro S hS; exact (mem_filter.mp hS).2
  · intro S _ D _ h; exact Subtype.ext h
  · intro T hT
    exact ⟨⟨T,tree_size G root hT⟩, mem_filter.mpr ⟨mem_univ _,hT⟩,rfl⟩
  · intro _ _; rfl

end
end DistinctCycleLengths.SpanningTree
