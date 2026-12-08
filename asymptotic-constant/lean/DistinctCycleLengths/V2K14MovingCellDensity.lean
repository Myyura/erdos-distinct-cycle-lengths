module
public import DistinctCycleLengths.V2K14SlotDensity
public import DistinctCycleLengths.V2K14PhysicalWindow

/-! The moving-layer density is rational on each ledger cell. Labelled
cycles with the same endpoints contribute with their full multiplicity. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open V2K14Fixed V2K14Moving Mesh V2MaskGraph V2XorCatalogue MetricFamily
open MeasureTheory Set Finset V2Completion
open scoped ENNReal

private theorem sum_charges {A : Type} (xs : List A) (ν : A → Measure ℝ)
    (q : A → ℚ) (i : CellIndex) (nn : ∀ a ∈ xs, 0 ≤ q a)
    (charges : ∀ a ∈ xs, (ν a).restrict (gridCell i) =
      ENNReal.ofReal (q a:ℝ) • volume.restrict (gridCell i)) :
    ((xs.map ν).sum).restrict (gridCell i) =
      ENNReal.ofReal ((xs.map q).sum:ℝ) • volume.restrict (gridCell i) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Measure.restrict_add,Rat.cast_add]
    rw [charges a List.mem_cons_self, ih (fun z h => nn z (List.mem_cons_of_mem _ h))
      (fun z h => charges z (List.mem_cons_of_mem _ h)),← add_smul,ENNReal.ofReal_add]
    · exact_mod_cast nn a List.mem_cons_self
    · have nz : 0 ≤ (xs.map q).sum := List.sum_nonneg fun z hz => by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        exact nn v (List.mem_cons_of_mem _ hv)
      exact_mod_cast nz

private theorem fin_charges {A : Type} [Fintype A] (ν : A → Measure ℝ) (q : A → ℚ)
    (i : CellIndex) (nn : ∀ a, 0 ≤ q a) (localEq : ∀ a, (ν a).restrict (gridCell i) =
      ENNReal.ofReal (q a:ℝ) • volume.restrict (gridCell i)) :
    (∑ a, ν a).restrict (gridCell i) =
      ENNReal.ofReal ((∑ a, q a : ℚ):ℝ) • volume.restrict (gridCell i) := by
  classical
  simpa using sum_charges (Finset.univ : Finset A).toList ν q i (fun x _ => nn x) (fun x _ => localEq x)

def affineHeight (r : AffineRow) (masks : List ℕ) (i : ℕ) : ℚ :=
  (masks.map (fun w => maskHeight r w i)).sum

theorem affineHeight_nonneg (r : AffineRow) (ms : List ℕ) (i : ℕ) : 0 ≤ affineHeight r ms i := by
  apply List.sum_nonneg
  intro h mem
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
  exact slotHeight_nonneg (by unfold rowMass; positivity) _ _

/-- The spectrum input is the physical equality provided for each checked
small, medium or large graph. A single cycle mask contributes one band. -/
theorem affine_row_cell (r : AffineRow) (ms : List ℕ) (data : r.valid) (den : r.edgeDen ∣ 320)
    (spectrum : (∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C)) =
      (ms.map (fun w => r.band (decode r.edges w))).sum)
    (nonflat : ∀ w ∈ ms, (endpointPair r w).1 ≠ (endpointPair r w).2) (i : CellIndex) :
    (∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C)).restrict (gridCell i) =
      ENNReal.ofReal (affineHeight r ms i.val:ℝ) • volume.restrict (gridCell i) := by
  rw [spectrum]
  apply sum_charges ms _ (fun w => maskHeight r w i.val)
  · exact fun _ _ => slotHeight_nonneg (by unfold rowMass; positivity) _ _
  · intro w hw
    rw [band_integer r data w,← endpointPair_eq]
    exact integerBand_cell _ den _ (nonflat _ hw) i

def tetraRowHeight (r : Tetra.Row) (i : ℕ) : ℚ :=
  ∑ k : Fin 7, slotHeight r.mass (r.lo[k],r.hi[k]) i

def tetraHeight (i : ℕ) : ℚ := (Tetra.rows.map (fun r => tetraRowHeight r i)).sum

private theorem tetra_positive : Tetra.rows.all (fun r => decide (0 ≤ r.mass)) := by decide +kernel

private theorem listed {R A : Type} [AddCommMonoid A] (rs : List R) (f : R → A) :
    (∑ i : Fin rs.length, f rs[i]) = (rs.map f).sum := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map _ _)

private theorem tetra_rows_cell (rs : List Tetra.Row) (pos : ∀ r ∈ rs, 0 ≤ r.mass) (i : CellIndex) :
    (∑ j : Fin rs.length, ∑ k : Fin 7, Mixture.band rs[j].mass rs[j].lo[k] rs[j].hi[k]).restrict (gridCell i) =
    ENNReal.ofReal ((rs.map (fun r => tetraRowHeight r i.val)).sum:ℝ) • volume.restrict (gridCell i) := by
  let ν (r : Tetra.Row) := ∑ k : Fin 7, Mixture.band r.mass r.lo[k] r.hi[k]
  rw [listed rs ν]
  apply sum_charges rs ν (fun r => tetraRowHeight r i.val)
  · exact fun r hr => sum_nonneg (fun _ _ => slotHeight_nonneg (pos r hr) _ _)
  · intro r hr
    exact fin_charges _ _ i (fun k => slotHeight_nonneg (pos r hr) (r.lo[k],r.hi[k]) i.val)
      (fun k => slot_charge r.mass (pos r hr) (r.lo[k],r.hi[k]) i)

theorem tetra_cell (i : CellIndex) :
    Tetra.packing.cycleMeasure.restrict (gridCell i) =
      ENNReal.ofReal (tetraHeight i.val:ℝ) • volume.restrict (gridCell i) := by
  rw [Tetra.packing_cycle_measure]
  exact tetra_rows_cell Tetra.rows (fun r hr => of_decide_eq_true (List.all_eq_true.mp tetra_positive r hr)) i

abbrev RowMasks := AffineRow × List ℕ

def checkedRowMasks (p : RowMasks) : Prop :=
  p.1.valid ∧ p.1.edgeDen ∣ 320 ∧
    (∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C)) =
      (p.2.map (fun w => p.1.band (decode p.1.edges w))).sum ∧
    ∀ w ∈ p.2, (endpointPair p.1 w).1 ≠ (endpointPair p.1 w).2

def affineLayerHeight (bindings : List RowMasks) (i : ℕ) : ℚ :=
  (bindings.map (fun p => affineHeight p.1 p.2 i)).sum

def movingRegister (i : CellIndex) : ℚ := ((layerEntries 0 cells i.val).2:ℚ)/scale

private theorem family_measure (rs : List AffineRow) :
    (family rs).cycleMeasure =
      (rs.map (fun r => ∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C))).sum :=
  listed rs (fun r => ∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C))

theorem affine_family_cell (bs : List RowMasks) (hs : ∀ p ∈ bs, checkedRowMasks p) (i : CellIndex) :
    (family (bs.map Prod.fst)).cycleMeasure.restrict (gridCell i) =
      ENNReal.ofReal (affineLayerHeight bs i.val:ℝ) • volume.restrict (gridCell i) := by
  rw [family_measure,List.map_map]
  apply sum_charges bs _ (fun p => affineHeight p.1 p.2 i.val)
  · exact fun _ _ => affineHeight_nonneg ..
  · intro p hp
    obtain ⟨ok,lattice,spectra,ne⟩ := hs p hp
    exact affine_row_cell p.1 p.2 ok lattice spectra ne i

private theorem affine_total_nonneg (bs : List RowMasks) (i : ℕ) : 0 ≤ affineLayerHeight bs i :=
  List.sum_nonneg fun _ h => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact affineHeight_nonneg ..

private theorem tetra_total_nonneg (i : ℕ) : 0 ≤ tetraHeight i :=
  List.sum_nonneg fun _ h => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have pos := of_decide_eq_true (List.all_eq_true.mp tetra_positive r hr)
    exact sum_nonneg fun _ _ => slotHeight_nonneg pos _ _

private theorem add_cells {ν μ : Measure ℝ} (i : CellIndex) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : ν.restrict (gridCell i) = ENNReal.ofReal (a:ℝ) • volume.restrict (gridCell i))
    (B : μ.restrict (gridCell i) = ENNReal.ofReal (b:ℝ) • volume.restrict (gridCell i)) :
    (ν+μ).restrict (gridCell i) = ENNReal.ofReal ((a+b:ℚ):ℝ) • volume.restrict (gridCell i) := by
  rw [Measure.restrict_add,A,B,← add_smul,Rat.cast_add,ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]

/-- Actual density of every moving law on a cell, before upward rounding. -/
theorem moving_cell (bs : List RowMasks) (layout : (bs.map Prod.fst).Perm V2K14Moving.rows)
    (hs : ∀ p ∈ bs, checkedRowMasks p) (i : CellIndex) :
    V2K14Moving.packing.cycleMeasure.restrict (gridCell i) =
      ENNReal.ofReal ((affineLayerHeight bs i.val + tetraHeight i.val:ℚ):ℝ) • volume.restrict (gridCell i) := by
  have part := affine_family_cell bs hs i
  have perm : (family (bs.map Prod.fst)).cycleMeasure = (family V2K14Moving.rows).cycleMeasure :=
    (family_measure _).trans (((layout.map _).sum_eq).trans (family_measure _).symm)
  rw [perm] at part
  rw [(join_budgets (family V2K14Moving.rows) Tetra.packing).2.2]
  exact add_cells i (affine_total_nonneg bs i.val) (tetra_total_nonneg i.val) part (tetra_cell i)

theorem moving_layer_of_rational_comparison (bs : List RowMasks) (layout : (bs.map Prod.fst).Perm V2K14Moving.rows)
    (hs : ∀ p ∈ bs, checkedRowMasks p)
    (upper : ∀ i : CellIndex, affineLayerHeight bs i.val + tetraHeight i.val ≤ movingRegister i) :
    CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge := by
  refine ⟨Window.moving_window,?_⟩
  intro i
  rw [moving_cell bs layout hs i]
  have cmp : ENNReal.ofReal ((affineLayerHeight bs i.val + tetraHeight i.val:ℚ):ℝ) ≤ movingCharge i := by
    apply ENNReal.ofReal_le_ofReal
    have real : ((affineLayerHeight bs i.val + tetraHeight i.val:ℚ):ℝ) ≤ (movingRegister i:ℝ) :=
      Rat.cast_le.mpr (upper i)
    simpa only [movingRegister,Rat.cast_div,Rat.cast_intCast] using real
  intro A
  exact mul_le_mul' cmp le_rfl

end DistinctCycleLengths.V2K14.Ledger
