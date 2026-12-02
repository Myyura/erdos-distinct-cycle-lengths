module
public import DistinctCycleLengths.PaperMeshTheorem
public import DistinctCycleLengths.CutoffSampleLaw

/-! The actual family in Lemma 4.7 is the marginal law of the retained
pieces. The same finite clock history determines all retained cycles of
one original metric graph. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths
open Mesh Mesh.Cutoff Mesh.Poisson MeasureTheory MetricFamily Finset
open scoped Classical

namespace Mesh.Cutoff.SampleCutoff
variable {I : Type*} {F : MetricFamily I} {k : ℕ} {c : ℝ} (D : SampleCutoff F k c) (adm : F.Admissible)

/-- The law and graph of each output row and the pathwise injection of
the joint collection of retained cycles into the input cycle set. -/
def Realizes : Prop :=
  D.Samplewise adm ∧ ∀ j : Fin (Fintype.card D.label),
    let i := (D.row j).1
    let p := (D.row j).2.val
    (D.output adm).graph j = BlockSplit.encoded (F.graph i.val) p.property.2.1 ∧
    (D.output adm).law j =
      ((F.law i.val).withDensity (fun w => ENNReal.ofReal
        (∑ h : History (F.edges i.val) D.schedule.steps,
          if p∈D.retained adm i w h then clockLaw D.schedule.duration w D.schedule.steps h else 0))).map
        (lengths (F.graph i.val) p)

theorem realizes (cn : 0≤c) (hk : 2≤k) : D.Realizes adm :=
  ⟨D.samplewise adm cn hk,fun j => ⟨rfl,D.law_at adm j⟩⟩

end Mesh.Cutoff.SampleCutoff

theorem lemma_4_7_samples {I : Type*} (F : MetricFamily I) (adm : F.Admissible)
    (cap : Measure.sum (typeCycles F)≤volume) {u η : ℝ} (cost : HasSum (typeCost F) u)
    {k : ℕ} (hk : 2≤k) (ep : 0<η) :
    ∃ D : SampleCutoff F k (3*256000), D.Realizes adm ∧
      let H := D.output adm
      H.Admissible ∧ H.cycleMeasure≤Measure.sum (typeCycles F) ∧
        (∀p,isCyclicBlock (H.graph p)=true) ∧ (∀p,(cycles (H.graph p)).card≤k^2) ∧
        H.integratedRank≤∑' i,typeRank F i ∧ H.integratedCost≤u ∧
        2*(∑' i,typeRank F i)-u-(24*256000+58)*u^((1:ℝ)/4)/k-η≤2*H.integratedRank-H.integratedCost := by
  obtain ⟨D,res⟩ := sample_cutoff_of_partitions F adm cap cost (by norm_num) lemma_4_3 hk ep
  exact ⟨D,D.realizes adm (by norm_num) hk,res⟩

end DistinctCycleLengths
