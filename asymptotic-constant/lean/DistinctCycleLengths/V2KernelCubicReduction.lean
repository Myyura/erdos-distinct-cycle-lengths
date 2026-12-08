module
public import DistinctCycleLengths.V2KernelCubicReference

/-! In a cubic irreducible kernel of girth at least thirteen, the
two surviving arms at opposite ends of a deleted edge have distinct
characters. This gives the induction step without a rim search. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh SimpleGraph RigidApex Deletion LongRim
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]

theorem high_rank_cubic_girth (rigid : VertexConnectivity H 3) (no : ThreeCut.NoThreeCut H)
    (large : 849≤sizeRank H) (leaves : KernelLeaves (sizeRank H-1)) (deg : ∀ x,H.degree x=3)
    (girth : ∀ c : Actual (numberedKernel (ends H)).graph,13≤c.val.card) :
    HasReserve (ends H) (strongCredit (ends H)) := by
  apply high_rank_character_reference_step H rigid large leaves
  have hr := rank_eq_cast H rigid
  simp only [RigidApex.rank,edgeFinset_card] at hr
  apply cubic_reference_of_arms _ (by change 2≤Fintype.card H.edgeSet;omega) _ _ (numbered_arms H rigid no) girth
  · intro z
    obtain ⟨x,rfl⟩ := (Fintype.equivFin X).surjective z
    rw [numbered_valence,deg];norm_num
  · intro e
    apply (Fintype.equivFin X).injective.ne
    let f := (Fintype.equivFin H.edgeSet).symm e
    have adj : H.Adj (ends H f).1 (ends H f).2 := by
      change s((ends H f).1,(ends H f).2)∈H.edgeSet
      rw [show s((ends H f).1,(ends H f).2)=f.val from f.val.out_eq]
      exact f.property
    exact adj.ne

def SparseShortCubicSources : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj],
    VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
    (∀ i,¬(explicitKernel i).represents (ends H)) →
    (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
    Fintype.card H.edgeSet < 3*(Fintype.card X-1) →
    (sizeRank H<849 ∨ (10*Fintype.card H.edgeSet<27*Fintype.card X ∧
      (∃ c : Actual (numberedKernel (ends H)).graph,c.val.card<167) ∧
      ((∀ x,H.degree x=3) → ∃ c : Actual (numberedKernel (ends H)).graph,c.val.card<13))) →
    HasReserve (ends H) (strongCredit (ends H))

theorem off_catalogue_entropy_of_cubic_short (finite : CatalogueBaseline) (base : SparseShortCubicSources) :
    OffCatalogueEntropy := by
  intro X _ _ H _ rigid cut off other
  have step : SparseInductionStep := by
    intro Y _ _ J _ jc jcCut miss miss' sparse leaves
    by_cases small : sizeRank J<849
    · exact base J jc jcCut miss miss' sparse (Or.inl small)
    by_cases dense : 27*Fintype.card Y≤10*Fintype.card J.edgeSet
    · exact high_rank_density_step J jc (by omega) leaves dense
    by_cases short : ∃ c : Actual (numberedKernel (ends J)).graph,c.val.card<167
    · by_cases cubicSmall : (∀ x,J.degree x=3) → ∃ c : Actual (numberedKernel (ends J)).graph,c.val.card<13
      · exact base J jc jcCut miss miss' sparse (Or.inr ⟨by omega,short,cubicSmall⟩)
      · push Not at cubicSmall
        exact high_rank_cubic_girth J jc jcCut (by omega) leaves cubicSmall.1 cubicSmall.2
    · push Not at short
      exact high_rank_long_rim J jc (by omega) leaves short
  obtain ⟨iso⟩ := numbered_represents (ends H)
  apply entropy_of_strong_reserve
  rw [credit_relabelling iso]
  exact reserve_transport iso.symm (strong_rank_reduction_step H finite step rigid cut off other)

end
end DistinctCycleLengths.V2.TwoState.Hull
