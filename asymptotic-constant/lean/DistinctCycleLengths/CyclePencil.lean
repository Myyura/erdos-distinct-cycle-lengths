module

public import DistinctCycleLengths.WeightedKirchhoff
public import DistinctCycleLengths.MatrixPencil

/-! # The spanning-tree generating polynomial restricted to a cycle -/

@[expose] public section
namespace DistinctCycleLengths.SpanningTree
open SimpleGraph Finset Matrix
open scoped Classical Matrix
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n)

theorem treeMatrix_posSemidef (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (treeMatrix G root w).PosSemidef := by
  simpa only [treeMatrix, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hw).mul_mul_conjTranspose_same (G.reducedIncMatrix ℝ root)

theorem treeMatrix_add (u w : Edge n → ℝ) :
    treeMatrix G root (u+w) = treeMatrix G root u + treeMatrix G root w := by
  simp only [treeMatrix, show diagonal (u+w) = diagonal u + diagonal w from (diagonal_add u w).symm, Matrix.mul_add, Matrix.add_mul]

theorem treeMatrix_sub (u w : Edge n → ℝ) :
    treeMatrix G root (u-w) = treeMatrix G root u - treeMatrix G root w := by
  simp only [treeMatrix, show diagonal (u-w) = diagonal u - diagonal w from (diagonal_sub u w).symm, Matrix.mul_sub, Matrix.sub_mul]

theorem treeMatrix_smul (z : ℝ) (w : Edge n → ℝ) :
    treeMatrix G root (z • w) = z • treeMatrix G root w := by
  simp only [treeMatrix, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem treeMatrix_one_det : (treeMatrix G root 1).det = (trees G).card := by
  rw [det_treeMatrix]; simp

theorem treeMatrix_one_posDef (hG : G.Connected) : (treeMatrix G root 1).PosDef := by
  apply (treeMatrix_posSemidef G root 1 (fun _ => zero_le_one)).posDef_iff_det_ne_zero.mpr
  rw [treeMatrix_one_det]
  exact_mod_cast (trees_nonempty G hG).card_pos.ne'

theorem spanningTreeGeneratingFactors (hG : G.Connected) (c : Finset (Edge n)) :
    ∃ w : {v : Fin n // v ≠ root} → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      ∀ z : ℝ, (∑ T ∈ trees G, (1+z)^(c ∩ T).card) =
        (trees G).card * ∏ i, (1+z*w i) := by
  let mask : Edge n → ℝ := fun e => if e ∈ c then 1 else 0
  let A := treeMatrix G root 1
  let B := treeMatrix G root mask
  have hp : A.PosDef := treeMatrix_one_posDef G root hG
  have hB : B.PosSemidef := by
    apply treeMatrix_posSemidef
    intro e; dsimp [mask]; split_ifs <;> norm_num
  have hAB : (A-B).PosSemidef := by
    dsimp [A,B]
    rw [← treeMatrix_sub]
    apply treeMatrix_posSemidef
    intro e; dsimp [mask]; split_ifs <;> norm_num
  obtain ⟨w,hw,hdet⟩ := determinantPencil A B hp hB hAB
  refine ⟨w,hw,fun z => ?_⟩
  have h := hdet z
  change (treeMatrix G root 1 + z • treeMatrix G root mask).det =
    (treeMatrix G root 1).det * _ at h
  rw [← treeMatrix_smul, ← treeMatrix_add, treeMatrix_one_det, det_treeMatrix] at h
  rw [← h]
  apply sum_congr rfl; intro T _
  have entry (e : Edge n) : ((1 : Edge n → ℝ) + z • mask) e =
      if e ∈ c then 1+z else 1 := by
    dsimp [mask]; split_ifs <;> simp
  simp_rw [entry]
  rw [Finset.prod_ite_mem, Finset.prod_const, inter_comm]

end
end DistinctCycleLengths.SpanningTree
