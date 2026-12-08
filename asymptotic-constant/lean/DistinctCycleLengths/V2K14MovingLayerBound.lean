module
public import DistinctCycleLengths.V2K14MovingSourceLayout
public import DistinctCycleLengths.V2K14MovingRegisteredLoad

/-! For the moving layer only the graph-cycle spectra and their grouped
multiplicities enter this interface. All masses, row indices, tetrahedral
marginals and 15,365 register comparisons have concrete certificates. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram
open V2K14Fixed

private theorem scaled_sum {A : Type} (xs : List A) (q : A → ℚ) (u : A → ℕ)
    (bounds : ∀ x∈xs,(scale:ℚ)*q x ≤ (u x:ℚ)) :
    (scale:ℚ)*(xs.map q).sum ≤ ((xs.map u).sum:ℕ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Nat.cast_add]
    exact add_le_add (bounds _ List.mem_cons_self) (ih fun y hy => bounds _ (List.mem_cons_of_mem _ hy))

theorem moving_charge_of_spectra (bs : List RowMasks) (layout : (bs.map Prod.fst).Perm V2K14Moving.rows)
    (spectra : ∀ p∈bs,checkedRowMasks p)
    (multiplicities : ∀ p∈bs,grouped (affineEnds p) (lookup p.1.sourceIndex)) :
    CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge := by
  apply moving_layer_of_rational_comparison bs layout spectra
  intro i
  let af (p : RowMasks) := rawLookup p.1.sourceIndex
  let tet (r : Tetra.Row) := rawLookup r.sourceIndex
  let values (r : PackedRow) := rowLoad r i.val
  have src : ((bs.map af) ++ (Tetra.rows.map tet)).Perm nativeRows := by
    have p := (layout.map (fun r => rawLookup r.sourceIndex)).append_right (Tetra.rows.map tet)
    apply List.Perm.trans _ source_layout
    simpa [af,tet,List.map_map,Function.comp_def] using p
  have valid (r : PackedRow) (hr : r∈(bs.map af ++ Tetra.rows.map tet)) :
      admissibleRow 15365 r := List.all_eq_true.mp nativeValid r (src.mem_iff.mp hr)
  have a := scaled_sum bs (fun p => affineHeight p.1 p.2 i.val) (fun p => values (af p)) (by
    intro p hp
    have mem : p.1∈V2K14Moving.rows := layout.mem_iff.mp (List.mem_map_of_mem (f:=Prod.fst) hp)
    exact affine_row_bound p (valid _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))
      (affine_mass_checked _ mem) (multiplicities _ hp) i.val)
  have b := scaled_sum Tetra.rows (fun r => tetraRowHeight r i.val) (fun r => values (tet r)) (by
    intro r hr
    have h := tetra_data r hr
    exact tetra_row_bound r (valid _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))) h.1 h.2 i.val)
  have totals := (src.map values).sum_eq
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def] at totals
  have cmp := add_le_add a b
  rw [← Nat.cast_add,totals] at cmp
  have reg : ((blockLoad nativeRows i.val:ℕ):ℚ) = ((layerEntries 0 cells i.val).2:ℚ) := by
    exact_mod_cast registered_load i
  unfold movingRegister
  apply (le_div_iff₀ (by norm_num [scale] : 0 < (scale:ℚ))).mpr
  rw [mul_comm,mul_add,← reg]
  exact cmp

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
