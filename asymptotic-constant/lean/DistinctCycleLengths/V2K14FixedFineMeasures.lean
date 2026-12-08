module
public import DistinctCycleLengths.V2K14FixedFineLocal
public import DistinctCycleLengths.V2K14FixedFineGlue
public import DistinctCycleLengths.V2K14MovingRegisteredLoad

/-! The moving uniform density is constant across each refined interval.
The original fixed monomial coefficients and the residual row then give
a local measure inequality; this includes all real Borel test sets. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual Set MeasureTheory V2Completion
open scoped ENNReal
noncomputable section

private theorem metadata (r : Row) (p : FineRow) (ok : p.good r) :
    p.cell<15365 ∧ p.cell*33323*CurrentResidual.scale ≤ 16000000*r.lo ∧
    16000000*r.hi ≤ (p.cell+1)*33323*CurrentResidual.scale ∧
    p.load = (literalWord >>> (96*p.cell)) % MovingHistogram.radix := by
  simp only [FineRow.good,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1

private theorem contained (r : Row) (p : FineRow) (h : p.good r) :
    span r ⊆ gridCell ⟨p.cell,(metadata r p h).1⟩ := by
  obtain ⟨_,a,b,_⟩ := metadata r p h
  have ll : leftEdge p.cell ≤ (lower r:ℝ) := by
    have le : (p.cell:ℝ)*33323*CurrentResidual.scale ≤ 16000000*r.lo := by exact_mod_cast a
    norm_num [leftEdge,cellWidth,lower,CurrentResidual.scale] at le ⊢
    linarith only [le]
  have hh : (upper r:ℝ) ≤ leftEdge (p.cell+1) := by
    have le : 16000000*(r.hi:ℝ) ≤ ((p.cell:ℝ)+1)*33323*CurrentResidual.scale := by exact_mod_cast b
    norm_num [leftEdge,cellWidth,upper,CurrentResidual.scale] at le ⊢
    linarith only [le]
  intro t mem
  have ends := And.intro (ll.trans mem.1.le) (mem.2.trans_le hh)
  unfold gridCell
  split
  · exact ⟨ends.1,ends.2.le⟩
  · exact ends

private theorem restrict_cap {S T : Set ℝ} {ν : Measure ℝ} {u : ℝ≥0∞} (sub : S ⊆ T)
    (h : ν.restrict T ≤ u • volume.restrict T) : ν.restrict S ≤ u • volume.restrict S := by
  have smaller := Measure.restrict_mono_measure h S
  rw [Measure.restrict_restrict_of_subset sub,Measure.restrict_smul,Measure.restrict_restrict_of_subset sub] at smaller
  exact smaller

theorem native_moving (r : Row) (p : FineRow) (ok : p.good r)
    (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge) :
    V2K14Moving.packing.cycleMeasure.restrict (span r) ≤
      ENNReal.ofReal (loadValue p) • volume.restrict (span r) := by
  let i : CellIndex := ⟨p.cell,(metadata r p ok).1⟩
  have exactUnits : (p.load:ℤ) = (layerEntries 0 cells i.val).2 :=
    (congrArg (fun n : ℕ => (n:ℤ)) (checked_digit r p ok)).trans (MovingHistogram.registered_digit i)
  have charge : movingCharge i = ENNReal.ofReal (loadValue p) := by
    have eq := congrArg (fun x : ℤ => ENNReal.ofReal ((x:ℝ)/(10^23:ℝ))) exactUnits.symm
    simpa only [movingCharge,Ledger.scale,loadValue,movingScale,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast] using eq
  calc
    _ ≤ movingCharge i • volume.restrict (span r) := restrict_cap (ν:=V2K14Moving.packing.cycleMeasure) (S:=span r) (T:=gridCell i) (u:=movingCharge i) (contained r p ok) (moving.2 i)
    _ = _ := congrArg (fun z : ℝ≥0∞ => z • volume.restrict (span r)) charge

theorem local_capacity (r : Row) (p : FineRow) (ok : p.good r)
    (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge)
    (fixed : V2K14Fixed.fixedFamily.cycleMeasure.restrict (span r) ≤ nativeMeasure r p) :
    V2K14.physical.cycleMeasure.restrict (span r) + weight r ≤ volume.restrict (span r) := by
  have equation := congrArg (fun ν : Measure ℝ => ν.restrict (span r)) V2K14.physical_cycle_measure
  have sumEq : V2K14.physical.cycleMeasure.restrict (span r) = V2K14Fixed.fixedFamily.cycleMeasure.restrict (span r)
      + V2K14Moving.packing.cycleMeasure.restrict (span r) :=
    equation.trans (Measure.restrict_add (μ:=V2K14Fixed.fixedFamily.cycleMeasure) (ν:=V2K14Moving.packing.cycleMeasure) (s:=span r))
  exact (congrArg (fun ν => ν + weight r) sumEq).le.trans
    (local_measures r p ok (V2K14Fixed.fixedFamily.cycleMeasure.restrict (span r))
      (V2K14Moving.packing.cycleMeasure.restrict (span r)) fixed (native_moving r p ok moving))

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile
