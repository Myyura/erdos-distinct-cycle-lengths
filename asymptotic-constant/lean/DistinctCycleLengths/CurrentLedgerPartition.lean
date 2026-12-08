module
public import DistinctCycleLengths.CurrentLedgerWindow

/-! The coarse K14 cells cover the closed length window. The final cell
includes the right endpoint, while all other cells are left-closed. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open Set MeasureTheory V2Completion
open scoped ENNReal Classical
noncomputable section

abbrev CellIndex := Fin 15365
def leftEdge (k : ℕ) : ℝ := k*cellWidth

theorem rightmost_edge : leftEdge 15365 = maxLength := by
  norm_num [leftEdge,cellWidth,maxLength]

private theorem width_pos : 0 < cellWidth := by norm_num [cellWidth]

theorem leftEdge_mono : Monotone leftEdge :=
  fun i j le => mul_le_mul_of_nonneg_right (by exact_mod_cast le) width_pos.le

def gridCell (i : CellIndex) : Set ℝ :=
  if i.val+1=15365 then Icc (leftEdge i.val) (leftEdge (i.val+1))
  else Ico (leftEdge i.val) (leftEdge (i.val+1))

theorem grid_first : gridCell 0 = Ico 0 cellWidth := by
  simp [gridCell,leftEdge]

theorem grid_last : gridCell 15364 = Icc (leftEdge 15364) maxLength := by
  change (if 15364+1=15365 then _ else _) = _
  norm_num [rightmost_edge]

theorem grid_measurable (i : CellIndex) : MeasurableSet (gridCell i) := by
  unfold gridCell
  split <;> measurability

private theorem in_edges {i : CellIndex} {t : ℝ} (ht : t∈gridCell i) :
    leftEdge i.val ≤ t ∧ t ≤ leftEdge (i.val+1) := by
  unfold gridCell at ht
  split at ht
  · exact ht
  · exact ⟨ht.1,ht.2.le⟩

private theorem disjoint_ordered {i j : CellIndex} (lt : i<j) :
    Disjoint (gridCell i) (gridCell j) := by
  have next : i.val+1 ≤ j.val := lt
  have nonlast : i.val+1 ≠ 15365 := by omega
  apply Set.disjoint_left.mpr
  intro t hi hj
  rw [gridCell,ite_eq_right nonlast] at hi
  exact (not_lt_of_ge ((leftEdge_mono next).trans (in_edges hj).1)) hi.2

theorem grid_disjoint : Pairwise (fun i j => Disjoint (gridCell i) (gridCell j)) := by
  intro i j ij
  rcases lt_or_gt_of_ne ij with h|h
  · exact disjoint_ordered h
  · exact (disjoint_ordered h).symm

theorem grid_cover : (⋃ i : CellIndex, gridCell i) = Icc 0 maxLength := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    obtain ⟨lo,up⟩ := in_edges hi
    have pos : 0 ≤ leftEdge i.val := mul_nonneg (Nat.cast_nonneg _) width_pos.le
    exact ⟨pos.trans lo,up.trans ((leftEdge_mono (show i.val+1 ≤ 15365 from i.isLt)).trans_eq rightmost_edge)⟩
  · rintro ⟨lo,up⟩
    rcases lt_or_eq_of_le up with ht|rfl
    · let n := ⌊t/cellWidth⌋₊
      have bound : n < 15365 := (Nat.floor_lt' (by decide)).mpr
        ((div_lt_iff₀ width_pos).mpr (by simpa only [← rightmost_edge,leftEdge] using ht))
      have low : leftEdge n ≤ t := (le_div_iff₀ width_pos).mp (Nat.floor_le (div_nonneg lo width_pos.le))
      have high : t < leftEdge (n+1) := by
        simpa only [leftEdge,Nat.cast_add,Nat.cast_one] using
          (div_lt_iff₀ width_pos).mp (Nat.lt_floor_add_one (t/cellWidth))
      apply mem_iUnion.mpr
      refine ⟨⟨n,bound⟩,?_⟩
      unfold gridCell
      split
      · exact ⟨low,high.le⟩
      · exact ⟨low,high⟩
    · apply mem_iUnion.mpr
      refine ⟨15364,?_⟩
      rw [grid_last]
      exact ⟨(leftEdge_mono (by decide : 15364 ≤ 15365)).trans_eq rightmost_edge,le_rfl⟩

def cellCeiling (i : CellIndex) : ℝ≥0∞ :=
  ENNReal.ofReal ((ceilingAt 0 cells i.val:ℝ)/scale)

/-- A point at a shared grid endpoint belongs to just one cell. For
Lebesgue density the two choices of the endpoint value are equivalent. -/
theorem envelope_on_cell (i : CellIndex) :
    (capacityWindow.withDensity ledgerEnvelope).restrict (gridCell i) =
      cellCeiling i • volume.restrict (gridCell i) := by
  have local_eq : (Set.Ioo 0 maxLength).indicator ledgerEnvelope =ᵐ[volume.restrict (gridCell i)]
      (fun _ => cellCeiling i) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (grid_measurable i),
      ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ)),
      ae_restrict_of_ae (Measure.ae_ne volume maxLength),
      ae_restrict_of_ae (Measure.ae_ne volume (leftEdge (i.val+1)))] with t ht h0 hT he
    obtain ⟨lo,up⟩ := in_edges ht
    have inside : t ∈ Set.Icc 0 maxLength := grid_cover ▸ mem_iUnion.mpr ⟨i,ht⟩
    have clip : t ∈ Set.Ioo 0 maxLength := ⟨lt_of_le_of_ne inside.1 h0.symm,lt_of_le_of_ne inside.2 hT⟩
    have ni : i.val ≤ ⌊t/cellWidth⌋₊ := Nat.le_floor ((le_div_iff₀ width_pos).mpr lo)
    have nj : ⌊t/cellWidth⌋₊ < i.val+1 := (Nat.floor_lt' (by omega)).mpr (by
      apply (div_lt_iff₀ width_pos).mpr
      simpa only [leftEdge] using lt_of_le_of_ne up he)
    simp only [indicator_of_mem clip,ledgerEnvelope,cellCeiling,show ⌊t/cellWidth⌋₊=i.val by omega]
  rw [capacityWindow,← withDensity_indicator measurableSet_Ioo,restrict_withDensity (grid_measurable i),
    withDensity_congr_ae local_eq,withDensity_const]

end
end DistinctCycleLengths.V2K14.Ledger
