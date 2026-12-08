module
public import DistinctCycleLengths.V2RationalCapacity

/-! A high-girth labelled graph gives a genuine packing supported above 2B,
of explicit positive profit. The same row forces positive mass in the tail
of every cycle price. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset MeasureTheory Set Filter
open MetricFamily
open scoped Classical ENNReal
noncomputable section

structure TailSeed (B : ℕ) where
  m : ℕ
  n : ℕ
  G : Mesh.Edges m n
  connected : Mesh.connectedOn G univ univ = true
  rank_pos : 0 < m+1-n
  dense : m ≤ 2*(m+1-n)
  girth : ∀ C ∈ Mesh.cycles G, 8*B < C.card

namespace TailSeed
variable {B : ℕ} (H : TailSeed B)

def count : ℕ := (Mesh.cycles H.G).card
theorem count_pos : 0 < H.count := card_pos.mpr
  ((PackingGeom.cycles_nonempty_iff_rank H.G H.connected).mpr H.rank_pos)

def tailRow : RationalRow where
  m := H.m
  n := H.n
  G := H.G
  connected := H.connected
  a _ := 1
  positive _ := by norm_num
  u := 1/4
  v := 1/2
  u_nonneg := by norm_num
  uv := by norm_num
  mass := 1/(4*H.count)
  mass_nonneg := by positivity

def gain : ℝ := ((H.m+1-H.n : ℕ):ℝ)/(4*H.count)
theorem gain_pos : 0 < H.gain := div_pos (by exact_mod_cast H.rank_pos)
  (mul_pos (by norm_num) (by exact_mod_cast H.count_pos))

def tailFamily := tableFamily (fun _ : Unit => H.tailRow)

theorem admissible : H.tailFamily.Admissible := fun _ =>
  ⟨H.tailRow.admissible.1,H.connected,H.tailRow.admissible.2⟩

theorem profit : H.gain ≤ 2*H.tailFamily.integratedRank-H.tailFamily.integratedCost := by
  change _ ≤ 2*(∑ _ : Unit, ((H.m+1-H.n:ℕ):ℝ)*H.tailRow.law.real univ) -
    ∑ _ : Unit, ∫ x, lengthOn univ x ∂H.tailRow.law
  simp only [Fintype.sum_unique,H.tailRow.law_mass,H.tailRow.law_cost]
  have dens : (H.m:ℝ) ≤ 2*((H.m+1-H.n:ℕ):ℝ) := by exact_mod_cast H.dense
  have hq : (0:ℝ) < H.count := by exact_mod_cast H.count_pos
  simp [gain,tailRow,RationalRow.cost,RationalRow.length]
  change _ ≤ _ - _ * (↑(Finset.univ : Finset (Fin H.m)).card:ℝ)
  rw [Finset.card_univ,Fintype.card_fin]
  field_simp
  nlinarith [show (0:ℝ) ≤ ((H.m+1-H.n:ℕ):ℝ) by positivity]

private theorem length (C : Finset (Fin H.m)) : H.tailRow.length C = C.card := by
  simp [tailRow,RationalRow.length]

theorem capacity : H.tailFamily.cycleMeasure ≤ volume.restrict (Ioi (2*(B:ℝ))) := by
  rw [tailFamily,Rounding.table_cycle_eq,← withDensity_indicator_one measurableSet_Ioi]
  apply withDensity_mono (ae_of_all _ fun t => ?_)
  simp only [Fintype.sum_unique]
  change (∑ C ∈ Mesh.cycles H.G, H.tailRow.density C t) ≤ (Ioi (2*(B:ℝ))).indicator 1 t
  have hq : (0:ℚ) < H.count := by exact_mod_cast H.count_pos
  have point (C : Finset (Fin H.m)) (hC : C ∈ Mesh.cycles H.G) :
      H.tailRow.density C t ≤ (Ioi (2*(B:ℝ))).indicator 1 t * ENNReal.ofReal (1/(H.count:ℝ)) := by
    by_cases h : t ∈ H.tailRow.band C
    · have gir : 8*(B:ℝ) < C.card := by exact_mod_cast H.girth C hC
      have len : (1/4:ℝ)*C.card ≤ t := by
        have := h.1
        change (↑(H.tailRow.u*H.tailRow.length C):ℝ) ≤ t at this
        rw [H.length C,Rat.cast_mul] at this
        norm_num [tailRow] at this ⊢
        exact this
      have beyond : t ∈ Ioi (2*(B:ℝ)) := by change _ < _; linarith
      change (H.tailRow.band C).indicator _ t ≤ _
      rw [indicator_of_mem h,indicator_of_mem beyond,Pi.one_apply,one_mul]
      apply ENNReal.ofReal_le_ofReal
      have cc : 1 ≤ (C.card:ℚ) := by exact_mod_cast ((Mesh.Subdivision.mem_cycles_iff _ _).mp hC).1.1.card_pos
      have hb : H.tailRow.height C ≤ 1/(H.count:ℚ) := by
        unfold RationalRow.height
        rw [H.length]
        change (1/(4*(H.count:ℚ)))/((1/2-1/4)*C.card) ≤ _
        field_simp
        nlinarith
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hb
    · simp [RationalRow.density,h]
  apply (sum_le_sum point).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  have qR : (0:ℝ) < H.count := by exact_mod_cast H.count_pos
  have cancel : (↑H.count:ℝ≥0∞)*ENNReal.ofReal (1/(H.count:ℝ)) = 1 := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    simp [qR.ne']
  rw [show (Mesh.cycles H.G).card = H.count from rfl,cancel,mul_one]

theorem price_tail {p : ℝ → ℝ} (price : IsCyclePrice p) :
    H.gain ≤ ∫ t in Ioi (2*(B:ℝ)), p t := by
  apply H.profit.trans (finite_price_bound_on H.tailFamily H.admissible measurableSet_Ioi ?_ H.capacity price)
  exact Ioi_subset_Ioi (by positivity)

end TailSeed
end
end DistinctCycleLengths.V2
