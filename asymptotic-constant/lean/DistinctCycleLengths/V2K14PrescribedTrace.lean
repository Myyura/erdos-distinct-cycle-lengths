module
public import DistinctCycleLengths.V2K14PrescribedTraceData
public import DistinctCycleLengths.V2K14FixedBandPhysical

/-! The actual 15 cycles of the bipartite row and seven tetrahedral
cycles occupy exactly their own uniform bands in the fixed ledger. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
open MeasureTheory Finset V2K14Fixed V2MaskGraph MetricFamily DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open scoped ENNReal
noncomputable section
set_option maxRecDepth 9000

def coordinates (r : AffineRow) (p : Nat × Nat) : ℚ × ℚ :=
  (320*p.1/r.edgeDen, 320*p.2/r.edgeDen)

private theorem rescale (r : AffineRow) (mass : ℚ) (hw : (mass:ℝ)=r.weight)
    (p : Nat × Nat) (nonflat : p.1<p.2) :
    Mixture.band mass (coordinates r p).1 (coordinates r p).2 = integerBand r p := by
  simp only [Mixture.band,coordinates,integerBand,ite_eq_right nonflat.ne,hw,Rat.cast_div,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_ofNat]
  congr 1 <;> unfold tick AffineRow.scale <;> ring

private theorem actual {m n : Nat} (r : Prescribed.Row m n)
    (xs : List (Finset (Fin m) × ℚ × ℚ))
    (complete : Mesh.cycles r.graph = (xs.map Prod.fst).toFinset)
    (unique : (xs.map Prod.fst).Nodup)
    (bands : ∀ p∈xs,r.law.map (lengthOn p.1) = Mixture.band r.mass p.2.1 p.2.2)
    (a : Trace) (base : AffineRow) (align : a.Aligned base) (mass : (r.mass:ℝ)=base.weight)
    (v : a.Valid Native.sweep)
    (layout : (xs.map Prod.snd).Perm ((a.groups.flatMap expandGroup).map (coordinates base)))
    (strict : (a.groups.flatMap expandGroup).all (fun p => decide (p.1<p.2)))
    (cap : Nat→Nat) (checks : ∀ j<49051,rawOK Native.sweep cap j) :
    (∑ C ∈ Mesh.cycles r.graph,r.law.map (lengthOn C)) = a.bandMeasure Native.sweep := by
  rw [complete,List.sum_toFinset _ unique,← group_sum a Native.sweep v base align 49051 cap rfl (by decide) checks]
  let amount := fun p : ℚ × ℚ => Mixture.band r.mass p.1 p.2
  calc
    _ = ((xs.map Prod.snd).map amount).sum := by
      simp only [List.map_map,Function.comp_def]
      exact congrArg List.sum (List.map_congr_left bands)
    _ = _ := (layout.map amount).sum_eq
    _ = _ := by
      simp only [List.map_map,Function.comp_def]
      apply congrArg List.sum
      exact List.map_congr_left (fun p hp => rescale base r.mass mass p
        (of_decide_eq_true (List.all_eq_true.mp strict p hp)))

theorem k33_original (cap : Nat→Nat) (checks : ∀ j<49051,rawOK Native.sweep cap j)
    (signs : ∀ i<Native.sweep.count,pieceOK Native.sweep i) :
    (∑ C ∈ Mesh.cycles Prescribed.k33.graph,Prescribed.k33.law.map (lengthOn C)) ≤
      Native.sweep.rowMeasure 207 49051 := by
  apply (actual Prescribed.k33 Prescribed.k33Bands Prescribed.k33_all_cycles (by decide +kernel)
    (fun p h => Prescribed.k33_spectrum h) kTrace kBase ⟨rfl,rfl,rfl,rfl⟩
    (by rw [show Prescribed.k33.mass=30236516242665149533080079223/250000000000000000000000000000000 by decide +kernel]; norm_num [kBase,AffineRow.weight,AffineRow.scale])
    k_valid (by decide +kernel) (by decide +kernel) cap checks).le.trans
  exact band_measure_le_row kTrace Native.sweep k_valid 49051 cap rfl checks signs

theorem tetra_original (cap : Nat→Nat) (checks : ∀ j<49051,rawOK Native.sweep cap j)
    (signs : ∀ i<Native.sweep.count,pieceOK Native.sweep i) :
    (∑ C ∈ Mesh.cycles Prescribed.tetra.graph,Prescribed.tetra.law.map (lengthOn C)) ≤
      Native.sweep.rowMeasure 751 49051 := by
  apply (actual Prescribed.tetra Prescribed.tetraBands Prescribed.tetra_all_cycles (by decide +kernel)
    (fun p h => Prescribed.tetra_spectrum h) tTrace tBase ⟨rfl,rfl,rfl,rfl⟩
    (by rw [show Prescribed.tetra.mass=37984834572165306055588677793/50000000000000000000000000000000000 by decide +kernel]; norm_num [tBase,AffineRow.weight,AffineRow.scale])
    t_valid (by decide +kernel) (by decide +kernel) cap checks).le.trans
  exact band_measure_le_row tTrace Native.sweep t_valid 49051 cap rfl checks signs

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile.PrescribedTrace
