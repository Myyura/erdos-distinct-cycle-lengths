module

public import DistinctCycleLengths.CutoffPartLift
public import DistinctCycleLengths.CutoffPartRank
public import DistinctCycleLengths.MetricCostCutoff

/-! From the paper's single balanced partition of each whole cyclic
block (Lemma 4.3) to the single structural input of Lemma 4.7. Both
partition sides may be disconnected. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Structure Subdivision BlockSplit EarCount
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ}

/-- The edge partition, integer rank balance, and the absolute rank-loss
inequality in Lemma 4.3, all on the original edge and vertex labels. -/
structure BalancedPartition (G : Edges m n) (A : Finset (Fin m)) (b q : ℕ) (c : ℝ) where
  left : Part G
  right : Part G
  disjoint : Disjoint left.edges right.edges
  cover : left.edges ∪ right.edges = A
  leftRank : 3*left.rank ≤ 2*(b:ℤ)
  rightRank : 3*right.rank ≤ 2*(b:ℤ)
  retained : (b:ℝ)-c*(1+(q:ℝ)/(b:ℝ)^2) ≤ (left.rank:ℝ)+(right.rank:ℝ)

/-- Quantification is only over whole cyclic blocks. -/
def WholeBalancedCuts (c : ℝ) : Prop :=
  ∀ {m n : ℕ} (G : Edges m n), isCyclicBlock G=true → 3 ≤ m+1-n →
    Nonempty (BalancedPartition G univ (m+1-n) (cycles G).card c)

theorem on_piece {c : ℝ} (cuts : WholeBalancedCuts c) (G : Edges m n) (p : Piece G) (hi : 3 ≤ pieceRank G p) :
    Nonempty (BalancedPartition G (edges G p) (pieceRank G p) (pieceCycles G p).card c) := by
  let A := p.val.1
  let U := p.val.2
  let H := encoded G p.property.2.1
  let e := edgeEmbedding A
  let v := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have ends (i) : G (e i) = (v (H i).1,v (H i).2) := by simp [H,encoded,labelled,e,v,A,U,edgeEmbedding,restricted]
  let S := (cuts H (encoded_block G p.property.2.1 p.property.2.2) hi).some
  let L := mapPart e v ends S.left
  let R := mapPart e v ends S.right
  have dis : Disjoint L.edges R.edges := (disjoint_map e).mpr S.disjoint
  have cover : L.edges ∪ R.edges = A := by
    change S.left.edges.map e ∪ S.right.edges.map e = A
    rw [← map_union,S.cover]
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact (A.equivFin.symm i).property
    · intro hj
      exact mem_map.mpr ⟨A.equivFin ⟨j,hj⟩,mem_univ _,by simp [e,edgeEmbedding]⟩
  have l : L.rank=S.left.rank := mapPart_rank e v ends _
  have r : R.rank=S.right.rank := mapPart_rank e v ends _
  refine ⟨⟨L,R,dis,cover,l ▸ S.leftRank,r ▸ S.rightRank,?_⟩⟩
  rw [l,r,piece_cycle_count]
  exact S.retained

theorem plan_from_partition {c : ℝ} (cn : 0≤c) (cuts : WholeBalancedCuts c)
    (G : Edges m n) (p : Piece G) (hi : 3 ≤ pieceRank G p) :
    ∃ S : Finset (Piece G), Separate G S ∧ (∀ q ∈ S, edges G q ⊆ edges G p) ∧
    (∀ q ∈ S,3*pieceRank G q ≤ 2*pieceRank G p) ∧
      (pieceRank G p:ℝ) - (3*c)*(pieceCycles G p).card/(pieceRank G p:ℝ)^2 ≤ ∑ q ∈ S, (pieceRank G q:ℝ) := by
  let cut := (on_piece cuts G p hi).some
  let L := partPieces cut.left
  let R := partPieces cut.right
  obtain ⟨ls,li,lr⟩ := partPieces_spec cut.left
  obtain ⟨rs,ri,rr⟩ := partPieces_spec cut.right
  have cross {a b} (ha : a ∈ L) (hb : b ∈ R) : Disjoint (edges G a) (edges G b) :=
    cut.disjoint.mono (li a ha) (ri b hb)
  have ds : Disjoint L R := disjoint_left.mpr fun a ha hb => a.property.1.ne_empty (disjoint_self.mp (cross ha hb))
  refine ⟨L ∪ R,?_,?_,?_,?_⟩
  · intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact ls _ ha _ hb ne
    · exact cross ha hb
    · exact (cross hb ha).symm
    · exact rs _ ha _ hb ne
  · intro a ha
    rw [← cut.cover]
    rcases mem_union.mp ha with ha|ha
    · exact (li a ha).trans subset_union_left
    · exact (ri a ha).trans subset_union_right
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · have le := single_le_sum (s:=L) (f:=fun a => (pieceRank G a:ℤ)) (fun a _ => Int.natCast_nonneg _) ha
      rw [lr] at le
      exact_mod_cast (show 3*(pieceRank G a:ℤ) ≤ 2*(pieceRank G p:ℤ) from by linarith [cut.leftRank])
    · have le := single_le_sum (s:=R) (f:=fun a => (pieceRank G a:ℤ)) (fun a _ => Int.natCast_nonneg _) ha
      rw [rr] at le
      exact_mod_cast (show 3*(pieceRank G a:ℤ) ≤ 2*(pieceRank G p:ℤ) from by linarith [cut.rightRank])
  · let b : ℝ := pieceRank G p
    let q : ℝ := (pieceCycles G p).card
    have bp : 0<b := by dsimp [b]; exact_mod_cast (show 0<pieceRank G p by omega)
    have count := cyclic_block_cycle_count (encoded G p.property.2.1) (encoded_block G p.property.2.1 p.property.2.2)
    rw [← piece_cycle_count] at count
    change pieceRank G p*(pieceRank G p+1)/2 ≤ (pieceCycles G p).card at count
    have int : pieceRank G p*(pieceRank G p+1) ≤ 2*(pieceCycles G p).card+1 := by omega
    have sq : b^2 ≤ 2*q := by
      dsimp [b,q]; exact_mod_cast (show (pieceRank G p)^2 ≤ 2*(pieceCycles G p).card by nlinarith)
    have unit : 1 ≤ 2*q/b^2 := (one_le_div (sq_pos_of_pos bp)).mpr sq
    have pay : c*(1+q/b^2) ≤ (3*c)*q/b^2 := by
      have le := mul_le_mul_of_nonneg_left unit cn
      simp only [div_eq_mul_inv] at le ⊢
      linarith
    rw [sum_union ds]
    have l : (∑ a ∈ L,(pieceRank G a:ℝ)) = (cut.left.rank:ℝ) := by exact_mod_cast lr
    have r : (∑ a ∈ R,(pieceRank G a:ℝ)) = (cut.right.rank:ℝ) := by exact_mod_cast rr
    rw [l,r]
    exact (sub_le_sub_left pay b).trans cut.retained

theorem balanced_rule_of_partitions {c : ℝ} (cn : 0≤c) (cuts : WholeBalancedCuts c) (G : Edges m n) :
    Nonempty (BalancedRule G (3*c)) := by
  let S (p) := if h : 3 ≤ pieceRank G p then (plan_from_partition cn cuts G p h).choose else ∅
  refine ⟨⟨S,?_,?_,?_,?_⟩⟩
  · intro p; by_cases h : 3≤pieceRank G p
    · simpa [S,h] using (plan_from_partition cn cuts G p h).choose_spec.1
    · simp [S,h,Separate]
  · intro p; by_cases h : 3≤pieceRank G p
    · simpa [S,h] using (plan_from_partition cn cuts G p h).choose_spec.2.1
    · simp [S,h]
  · intro p h; simpa [S,h] using (plan_from_partition cn cuts G p h).choose_spec.2.2.1
  · intro p h; simpa [S,h] using (plan_from_partition cn cuts G p h).choose_spec.2.2.2

end
end DistinctCycleLengths.Mesh.Cutoff
