module
public import DistinctCycleLengths.CutoffClockSchedule
public import DistinctCycleLengths.CutoffCycleInjection
public import DistinctCycleLengths.MeshCountableRounding
public import DistinctCycleLengths.MetricFamilyOperations

/-! A finite cutoff schedule constructs the output law from the source
lengths and one common clock history for all pieces of that sample. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily Poisson BlockSplit
open scoped Classical

structure SampleCutoff {I : Type*} (F : MetricFamily I) (k : ℕ) (c : ℝ) where
  source : Finset I
  rules : ∀i : ↥source,BalancedRule (F.graph i.val) c
  schedule : StageSchedule

namespace SampleCutoff
variable {I : Type*} {F : MetricFamily I} {k : ℕ} {c : ℝ} (D : SampleCutoff F k c) (adm : F.Admissible)

abbrev label := (i : ↥D.source) × Small (F.graph i.val) k
abbrev row := (Fintype.equivFin D.label).symm

def output := (assembleFamily (byType (finitePart F D.source) (fun i => adm i.val) D.rules k
  D.schedule.threshold D.schedule.duration D.schedule.nonnegative D.schedule.steps)).reindex D.row

def retained (i : ↥D.source) (w : Fin (F.edges i.val)→ℝ)
    (h : History (F.edges i.val) D.schedule.steps) :=
  frozen (F.graph i.val) k (stageState (F.graph i.val) (D.rules i) k D.schedule.threshold
    (vertices_pos (finitePart F D.source) (fun j => adm j.val) i) w D.schedule.steps h)

def Samplewise : Prop :=
  ∀ (i : ↥D.source) (w : Fin (F.edges i.val)→ℝ), (∀e,0≤w e) →
    ∀ h : History (F.edges i.val) D.schedule.steps,
      Function.Injective (cycleSource (P:=D.retained adm i w h) (F.graph i.val)) ∧
      ∀ x : RetainedCycle (F.graph i.val) (D.retained adm i w h),
        lengthOn x.2.val (lengths (F.graph i.val) x.1.val w)=
          lengthOn (cycleSource (F.graph i.val) x).val w

theorem samplewise (cn : 0≤c) (hk : 2≤k) : D.Samplewise adm := by
  intro i w wp h
  have sep := (valid_stage (F.graph i.val) (D.rules i) k D.schedule.threshold
    (vertices_pos (finitePart F D.source) (fun j => adm j.val) i) w cn hk D.schedule.positive wp _ h).1
  have inside : Separate (F.graph i.val) (D.retained adm i w h) :=
    fun a ha b hb => sep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  obtain ⟨inj,len⟩ := sample_cycle_injection (F.graph i.val) inside
  exact ⟨inj,fun x => len x w⟩

/-- Each numbered output row is exactly the restriction of the source law,
weighted by the probability that this piece was retained in the joint sample. -/
theorem law_at (j : Fin (Fintype.card D.label)) :
    let i := (D.row j).1
    let p := (D.row j).2.val
    (D.output adm).law j =
      ((F.law i.val).withDensity (fun w => ENNReal.ofReal
        (∑ h : History (F.edges i.val) D.schedule.steps,
          if p∈D.retained adm i w h then clockLaw D.schedule.duration w D.schedule.steps h else 0))).map
        (lengths (F.graph i.val) p) := rfl

end SampleCutoff
end DistinctCycleLengths.Mesh.Cutoff
