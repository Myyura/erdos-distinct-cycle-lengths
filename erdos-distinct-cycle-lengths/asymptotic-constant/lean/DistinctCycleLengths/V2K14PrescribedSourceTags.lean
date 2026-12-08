module
public import DistinctCycleLengths.V2K14FixedSourceLaws

/-! The identifiers of the two prescribed graph distributions are unique
among all entries of the original fixed table. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
open V2K14Fixed
set_option maxRecDepth 9000

def bipartiteIndex : FixedIndex := .inr (.inr (.inr (.inr (.inl ()))))
def tetraIndex : FixedIndex := .inr (.inr (.inr (.inr (.inr (.inl ())))))

private def avoids (n : Nat) : Bool := decide (n%969 ≠ 207 ∧ n%969 ≠ 751)
private theorem a0 : V2K14FixedAffine00.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a1 : V2K14FixedAffine01.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a2 : V2K14FixedAffine02.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a3 : V2K14FixedAffine03.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a4 : V2K14FixedAffine04.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a5 : V2K14FixedAffine05.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a6 : V2K14FixedAffine06.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a7 : V2K14FixedAffine07.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a8 : V2K14FixedAffine08.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a9 : V2K14FixedAffine09.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a10 : V2K14FixedAffine10.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a11 : V2K14FixedAffine11.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a12 : V2K14FixedAffine12.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem a13 : V2K14FixedAffine13.rows.all (fun r => avoids r.sourceIndex) := by decide +kernel
private theorem affine_safe : affineRows.all (fun r => avoids r.sourceIndex) := by
  simp only [affineRows,List.all_append,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,Bool.and_self]

private theorem sphere_safe : sphereRows.all (fun r => avoids r.base.sourceIndex) := by decide +kernel
private theorem simplex_safe : simplexRows.all (fun r => avoids r.base.sourceIndex) := by decide +kernel
private theorem product_safe : productRows.all (fun r => avoids r.base.sourceIndex) := by decide +kernel

theorem source_tags (k : FixedIndex) : (sourceNumber k % 969=207 ↔ k=bipartiteIndex) ∧
    (sourceNumber k % 969=751 ↔ k=tetraIndex) := by
  rcases k with k|k|k|k|k|k|k
  · have h : affineRows[k].sourceIndex%969 ≠ 207 ∧ affineRows[k].sourceIndex%969 ≠ 751 :=
      of_decide_eq_true (List.all_eq_true.mp affine_safe _ (List.getElem_mem _))
    simpa [sourceNumber,bipartiteIndex,tetraIndex] using h
  · have h : sphereRows[k].base.sourceIndex%969 ≠ 207 ∧ sphereRows[k].base.sourceIndex%969 ≠ 751 :=
      of_decide_eq_true (List.all_eq_true.mp sphere_safe _ (List.getElem_mem _))
    simpa [sourceNumber,bipartiteIndex,tetraIndex] using h
  · have h : simplexRows[k].base.sourceIndex%969 ≠ 207 ∧ simplexRows[k].base.sourceIndex%969 ≠ 751 :=
      of_decide_eq_true (List.all_eq_true.mp simplex_safe _ (List.getElem_mem _))
    simpa [sourceNumber,bipartiteIndex,tetraIndex] using h
  · have h : productRows[k].base.sourceIndex%969 ≠ 207 ∧ productRows[k].base.sourceIndex%969 ≠ 751 :=
      of_decide_eq_true (List.all_eq_true.mp product_safe _ (List.getElem_mem _))
    simpa [sourceNumber,bipartiteIndex,tetraIndex] using h
  · cases k; norm_num [sourceNumber,bipartiteIndex,tetraIndex]
  · cases k; norm_num [sourceNumber,bipartiteIndex,tetraIndex]
  · cases k
    norm_num [sourceNumber,bipartiteIndex,tetraIndex,show tiltedRow.base.sourceIndex=52 by decide +kernel]

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
