module
public import DistinctCycleLengths.V2KernelLongRimSource

/-! The endpoint reference removes all sufficiently long-girth
irreducible kernels from the high-rank sparse induction. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex Mesh Deletion LongRim TwoTrees
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]
omit [Fintype X] [DecidableEq X] [DecidableRel H.Adj] in
private theorem ends_ne (e : H.edgeSet) : (ends H e).1≠(ends H e).2 := by
  have edge : s((ends H e).1,(ends H e).2)∈H.edgeSet := by
    rw [show s((ends H e).1,(ends H e).2)=e.val from e.val.out_eq]
    exact e.property
  exact (H.mem_edgeSet.mp edge).ne

theorem numbered_incidence (e : H.edgeSet) (v : X) :
    incidence (numberedKernel (ends H)).graph ((Fintype.equivFin H.edgeSet) e) ((Fintype.equivFin X) v)=
      if v∈e.val then 1 else 0 := by
  let ee := Fintype.equivFin H.edgeSet
  let vv := Fintype.equivFin X
  have different := ends_ne H e
  have mem : v∈e.val ↔ v=(ends H e).1 ∨ v=(ends H e).2 := by
    conv_lhs => rw [←e.val.out_eq]
    exact Sym2.mem_iff
  change (if vv (ends H (ee.symm (ee e))).1=vv v then (1:ℝ) else 0)+
    (if vv (ends H (ee.symm (ee e))).2=vv v then 1 else 0)=_
  simp only [ee.symm_apply_apply,Equiv.apply_eq_iff_eq,mem]
  by_cases a : (ends H e).1=v <;> by_cases b : (ends H e).2=v <;> simp_all
  exact ⟨Ne.symm a,Ne.symm b⟩

theorem numbered_valence (v : X) : valence (numberedKernel (ends H)).graph ((Fintype.equivFin X) v)=H.degree v := by
  let ee := Fintype.equivFin H.edgeSet
  let vv := Fintype.equivFin X
  let D : Edges (Fintype.card H.edgeSet) (Fintype.card X) := fun i => onEnds vv (ends H (ee.symm i))
  have single (e : H.edgeSet) :
      incidence D (ee e) (vv v)=if v∈e.val then 1 else 0 := by
    exact numbered_incidence H e v
  let toPhysical : {e : H.edgeSet // v∈e.val} ≃ H.incidenceSet v :=
    ⟨fun e => ⟨e.val.val,⟨e.val.property,e.property⟩⟩,
      fun e => ⟨⟨e.val,e.property.1⟩,e.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  change (∑ e,incidence D e (vv v))=_
  rw [←ee.sum_comp (fun e => incidence D e (vv v))]
  simp only [single,sum_boole]
  have h := Fintype.card_congr toPhysical
  rw [H.card_incidenceSet_eq_degree] at h
  exact_mod_cast (by simpa only [Fintype.card_subtype] using h : (univ.filter (fun e : H.edgeSet => v∈e.val)).card=H.degree v)

theorem high_rank_long_rim (rigid : VertexConnectivity H 3) (large : 849≤sizeRank H)
    (leaves : KernelLeaves (sizeRank H-1)) (girth : ∀ c : Actual (numberedKernel (ends H)).graph,167≤c.val.card) :
    HasReserve (ends H) (strongCredit (ends H)) := by
  apply high_rank_reference_step H rigid large leaves
  have hr := rank_eq_cast H rigid
  simp only [RigidApex.rank,edgeFinset_card] at hr
  apply reference_long_rim _ (by change 2≤Fintype.card H.edgeSet;omega) _ _ girth
  · intro z
    obtain ⟨v,rfl⟩ := (Fintype.equivFin X).surjective z
    rw [numbered_valence]
    exact_mod_cast degree_lower H rigid v
  · intro z
    apply (Fintype.equivFin X).injective.ne
    exact ends_ne H _

def SparseShortSource : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj],
    VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
    (∀ i,¬(explicitKernel i).represents (ends H)) →
    (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
    Fintype.card H.edgeSet < 3*(Fintype.card X-1) →
    (sizeRank H<849 ∨ (10*Fintype.card H.edgeSet<27*Fintype.card X ∧
      ∃ c : Actual (numberedKernel (ends H)).graph,c.val.card<167)) →
    HasReserve (ends H) (strongCredit (ends H))

theorem off_catalogue_entropy_of_short (finite : CatalogueBaseline) (base : SparseShortSource) :
    OffCatalogueEntropy := by
  intro X _ _ H _ rigid cut off other
  have step : SparseInductionStep := by
    intro Y _ _ J _ jc jcCut miss miss' sparse leaves
    by_cases small : sizeRank J<849
    · exact base J jc jcCut miss miss' sparse (Or.inl small)
    by_cases dense : 27*Fintype.card Y≤10*Fintype.card J.edgeSet
    · exact high_rank_density_step J jc (by omega) leaves dense
    by_cases short : ∃ c : Actual (numberedKernel (ends J)).graph,c.val.card<167
    · exact base J jc jcCut miss miss' sparse (Or.inr ⟨by omega,short⟩)
    push Not at short
    exact high_rank_long_rim J jc (by omega) leaves short
  obtain ⟨iso⟩ := numbered_represents (ends H)
  apply entropy_of_strong_reserve
  rw [credit_relabelling iso]
  exact reserve_transport iso.symm (strong_rank_reduction_step H finite step rigid cut off other)

end
end DistinctCycleLengths.V2.TwoState.Hull
