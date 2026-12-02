module

public import DistinctCycleLengths.CutoffFamily

/-! Each original cycle can occur in at most one frozen block per clock
history. This bounds the output cycle measure against the original measure
on every Borel set, without assuming distinct real cycle lengths. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset BlockSplit Subdivision EarCount MeasureTheory MetricFamily
open scoped Classical BigOperators ENNReal
noncomputable section
variable {m n k : ℕ} (G : Edges m n) (hn : 0<n) (dt : ℝ) (t : ℕ)

private def containing (C : Finset (Fin m)) : Finset (Small G k) := univ.filter (fun a => C ⊆ edges G a.val)

private theorem cycle_weight (dp : 0 ≤ dt) (w : Fin m → ℝ) (wp : ∀ e, 0 ≤ w e)
    {C : Finset (Fin m)} (ne : C.Nonempty) :
    (∑ a ∈ containing (k:=k) G C, rowWeight G k hn dt t w a.val) ≤ 1 := by
  obtain ⟨sep,good,_⟩ := root_valid G hn wp
  unfold rowWeight
  rw [sum_comm]
  apply le_trans _ (show (∑ h : History m t, historyMass (survival dt w) h) = 1 by
    simpa [expected] using expected_const (survival dt w) t 1).le
  apply sum_le_sum
  intro h _
  let P := piecesAt G k hn t h w
  let S := (containing (k:=k) G C).filter (fun a => a.val ∈ frozen G k P)
  have card : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra eq
    obtain ⟨hca,hpa⟩ := mem_filter.mp ha
    obtain ⟨hcb,hpb⟩ := mem_filter.mp hb
    have separate := (state_valid G k w _ wp sep good t h).1
    have dis := separate a.val (mem_filter.mp hpa).1 b.val (mem_filter.mp hpb).1 (fun e => eq (Subtype.ext e))
    obtain ⟨e,he⟩ := ne
    exact disjoint_left.mp dis ((mem_filter.mp hca).2 he) ((mem_filter.mp hcb).2 he)
  rw [← sum_filter]
  change (∑ _a ∈ S, historyMass (survival dt w) h) ≤ _
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (history_pos dp wp h) (by exact_mod_cast card)

variable (μ : Measure (Fin m → ℝ)) (dp : 0 ≤ dt) (pos : ∀ᵐ w ∂μ, ∀ e, 0<w e)
include dp pos

private theorem dominated_tilts {C : Finset (Fin m)} (ne : C.Nonempty) :
    (∑ a ∈ containing (k:=k) G C, tilted (k:=k) G hn dt t μ a.val) ≤ μ := by
  let rate (a : Small G k) (w : Fin m → ℝ) := ENNReal.ofReal (rowWeight G k hn dt t w a.val)
  have sum_density (s : Finset (Small G k)) : (∑ a ∈ s, tilted (k:=k) G hn dt t μ a.val) =
      μ.withDensity (fun w => ∑ a ∈ s, rate a w) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      rw [ih]
      exact (withDensity_add_left (measurable_rowWeight G k hn dt t a.val).ennreal_ofReal _).symm
  rw [sum_density]
  apply le_trans _ withDensity_one.le
  apply withDensity_mono
  filter_upwards [pos] with w wp
  have nonneg (a : Small G k) : 0 ≤ rowWeight G k hn dt t w a.val := (rowWeight_bounds G k hn dp t (fun e => (wp e).le) _).1
  change (∑ a ∈ containing (k:=k) G C, ENNReal.ofReal (rowWeight G k hn dt t w a.val)) ≤ 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => nonneg a)]
  exact ENNReal.ofReal_le_one.mpr (cycle_weight G hn dt t dp w (fun e => (wp e).le) ne)

theorem output_cycleMeasure :
    (output (k:=k) G hn dt t μ).cycleMeasure ≤ ∑ C ∈ cycles G, μ.map (lengthOn C) := by
  let ρ (a : Small G k) := tilted (k:=k) G hn dt t μ a.val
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
  exact Measure.map_mono (dominated_tilts G hn dt t μ dp pos ne) (measurable_lengthOn C)

end
end DistinctCycleLengths.Mesh.Cutoff
