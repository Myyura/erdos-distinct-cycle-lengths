module

public import DistinctCycleLengths.CutoffOutcome

/-! Each original cycle can occur in at most one frozen block per clock
history. This bounds the output cycle measure against the original measure
on every Borel set, without assuming distinct real cycle lengths. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset BlockSplit Subdivision EarCount MeasureTheory MetricFamily
open scoped Classical BigOperators ENNReal
noncomputable section
variable {m n k : ℕ} (G : Edges m n) (R : Outcome G k)
namespace Outcome
def containing (C : Finset (Fin m)) : Finset (Small G k) := univ.filter (fun a => C ⊆ edges G a.val)
def Conservative : Prop := ∀ {w}, (∀ e, 0 ≤ w e) → ∀ {C : Finset (Fin m)}, C.Nonempty →
    ∑ a ∈ containing (k:=k) G C, R.weight w a.val ≤ 1
variable (μ : Measure (Fin m → ℝ)) (stable : Conservative G R) (pos : ∀ᵐ w ∂μ, ∀ e, 0<w e)
include stable pos

private theorem dominated_tilts {C : Finset (Fin m)} (ne : C.Nonempty) :
    (∑ a ∈ containing (k:=k) G C, tilted G R μ a.val) ≤ μ := by
  let rate (a : Small G k) (w : Fin m → ℝ) := ENNReal.ofReal (R.weight w a.val)
  have sum_density (s : Finset (Small G k)) : (∑ a ∈ s, tilted G R μ a.val) =
      μ.withDensity (fun w => ∑ a ∈ s, rate a w) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      rw [ih]
      exact (withDensity_add_left (R.measurable a.val).ennreal_ofReal _).symm
  rw [sum_density]
  apply le_trans _ withDensity_one.le
  apply withDensity_mono
  filter_upwards [pos] with w wp
  have nonneg (a : Small G k) : 0 ≤ R.weight w a.val := (R.bounds (fun e => (wp e).le) _).1
  change (∑ a ∈ containing (k:=k) G C, ENNReal.ofReal (R.weight w a.val)) ≤ 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => nonneg a)]
  exact ENNReal.ofReal_le_one.mpr (stable (fun e => (wp e).le) ne)

theorem output_cycleMeasure :
    (output G R μ).cycleMeasure ≤ ∑ C ∈ cycles G, μ.map (lengthOn C) := by
  let ρ (a : Small G k) := tilted G R μ a.val
  let H (a : Small G k) := encoded G a.val.property.2.1
  have row (a : Small G k) : (∑ s ∈ cycles (H a), ((ρ a).map (lengths G a.val)).map (lengthOn s)) ≤
      ∑ C ∈ pieceCycles G a.val, (ρ a).map (lengthOn C) := by
    let e := edgeEmbedding (edges G a.val)
    have eq (s : Finset (Fin (edges G a.val).card)) :
        ((ρ a).map (lengths G a.val)).map (lengthOn s) = (ρ a).map (lengthOn (s.map e)) := by
      rw [Measure.map_map (measurable_lengthOn _) (measurable_lengths G a.val)]
      exact congrArg (Measure.map · (ρ a)) (funext (restricted_length G a.val s))
    calc
      _ = ∑ s ∈ cycles (H a), (ρ a).map (lengthOn (s.map e)) := sum_congr rfl fun s _ => eq s
      _ = ∑ C ∈ (cycles (H a)).image (Finset.map e), (ρ a).map (lengthOn C) :=
        (sum_image (s:=cycles (H a)) (g:=Finset.map e) (f := fun C => (ρ a).map (lengthOn C)) (map_injective e).injOn).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => bot_le)
        intro C hc
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
        refine mem_filter.mpr ⟨encoded_cycle G a.val.property.2.1 hs,?_⟩
        intro f hf
        obtain ⟨b,-,rfl⟩ := mem_map.mp hf
        exact ((edges G a.val).equivFin.symm b).property
  apply (sum_le_sum (s:=univ) (fun a _ => row a)).trans
  simp_rw [pieceCycles,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro C hc
  have ne := ((mem_cycles_iff G C).mp hc).1.1
  rw [← sum_filter]
  change (∑ a ∈ containing (k:=k) G C, (ρ a).map (lengthOn C)) ≤ μ.map (lengthOn C)
  rw [← Measure.map_finset_sum (measurable_lengthOn C).aemeasurable]
  exact Measure.map_mono (dominated_tilts G R μ stable pos ne) (measurable_lengthOn C)

end Outcome
end
end DistinctCycleLengths.Mesh.Cutoff
