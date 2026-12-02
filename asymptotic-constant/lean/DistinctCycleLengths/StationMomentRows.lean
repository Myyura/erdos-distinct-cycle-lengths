module
public import DistinctCycleLengths.StationLimitRows
public import DistinctCycleLengths.StationMeasureMoment
public import DistinctCycleLengths.StationPairCount

/-! Bounding the integrated clipped path count by the original length, rank
and short-cycle capacity, for arbitrary Borel laws of the lengths. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset MeasureTheory MetricFamily Mesh MetricTrees RigidApex
open scoped Classical

variable {m n : ℕ} {G : Edges m n}

def TreeRow.stationLength (r : TreeRow G) (x : Fin m → ℝ) (i : Fin r.stationCount) : ℝ :=
  ∑ e,x (r.edge (.inr ⟨i,e⟩))

theorem TreeRow.private_length_le (r : TreeRow G) {x : Fin m → ℝ} (pos : ∀ e,0≤x e) :
    (∑ i,r.stationLength x i) ≤ lengthOn univ x := by
  let E : (Σ i, Fin (r.privateEdges i)) → Fin m := fun z => r.edge (.inr z)
  have inj : Function.Injective E := fun _ _ eq => Sum.inr.inj (r.edge.injective eq)
  change (∑ i, ∑ e,x (E ⟨i,e⟩)) ≤ _
  rw [← Fintype.sum_sigma',← sum_image (fun a _ b _ eq => inj eq)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pos _)

theorem short_eq_card (G : Edges m n) {b : ℝ} {x : Fin m → ℝ} (pos : ∀ e, 0≤x e) :
    shortCount G b x = (((cycles G).filter (fun c => lengthOn c x ≤ b)).card:ℝ) := by
  unfold shortCount
  rw [card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  have low : 0≤lengthOn c x := sum_nonneg (fun e _ => pos e)
  by_cases high : lengthOn c x ≤ b <;> simp [Set.indicator,low,high]

theorem TreeRow.bucket_count (r : TreeRow G) {x : Fin m → ℝ} (pos : ∀ e,0≤x e) {h : ℕ} (hp : 0<h) :
    ((univ.image (r.mark h x)).card:ℝ)*h ≤ h+2*lengthOn univ x := by
  have h0 : 0<(h:ℝ) := by exact_mod_cast hp
  let N := ⌊(2*lengthOn univ x)/(h:ℝ)⌋₊
  have inside : univ.image (r.mark h x) ⊆ range (N+1) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ h0).mpr (r.mark_bound pos hp i))))
  have wc : ((univ.image (r.mark h x)).card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (card_le_card inside).trans_eq (card_range _)
  have Wpos : 0≤lengthOn univ x := sum_nonneg (fun e _ => pos e)
  have maxMark : (N:ℝ)*h ≤ 2*lengthOn univ x := (le_div_iff₀ h0).mp (Nat.floor_le (div_nonneg (by positivity) h0.le))
  linarith only [mul_le_mul_of_nonneg_right wc h0.le,maxMark]

set_option backward.isDefEq.respectTransparency false in
/-- The choice of paths may depend on the length vector. All quantities
integrated below are expressed directly in measurable source data. -/
theorem TreeRow.point_moment (r : TreeRow G) {h V : ℕ}
    (h2 : 2≤h) (many : h≤V) {x : Fin m → ℝ} (pos : ∀ e,0≤x e) :
    ((Row.stations r).atom.clipped V h:ℝ) ≤
      3*lengthOn univ x+2*((m+1-n:ℕ):ℝ)+(2/h)*shortCount G (3*h) x := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have Wpos : 0≤lengthOn univ x := sum_nonneg (fun e _ => pos e)
  have ct0 : 0≤shortCount G (3*h) x := by rw [short_eq_card G pos]; positivity
  by_cases rich : V < r.stationCount ∧ 2 ≤ r.stationCount
  · let P (i : Fin r.stationCount) := terminalPaths r.station i
    let p (i : Fin r.stationCount) := min (P i).card h
    choose selected sub size using fun i => exists_subset_card_eq (s:=P i) (min_le_left (P i).card h)
    let C (i) := if r.stationLength x i≤h then selected i else ∅
    have available (i) : C i ⊆ P i := by by_cases le : r.stationLength x i≤h <;> simp [C,le,sub]
    have short (i) : (C i).Nonempty → r.stationLength x i≤h := by
      by_contra! bad
      simpa [C,not_le.mpr bad.2] using bad.1
    have count (i) : (C i).card ≤ h := by by_cases le : r.stationLength x i≤h <;> simp [C,le,size]
    have full (i) : (p i:ℝ) ≤ ((C i).card:ℝ)+r.stationLength x i := by
      have cost : 0≤r.stationLength x i := sum_nonneg (fun _ _ => pos _)
      by_cases le : r.stationLength x i≤h
      · simp [C,le,size,p,cost]
      · have : (p i:ℝ) ≤ h := by exact_mod_cast (min_le_right (P i).card h)
        simp [C,le]; linarith
    have stats := sum_le_sum (s:=univ) (fun i _ => full i)
    rw [sum_add_distrib] at stats
    have b := interval_moment (r.mark h x) (fun i => ((C i).card:ℝ)) (fun _ => by positivity)
      (fun i => Nat.cast_le.mpr (count i))
    have cross := r.short_pairs (by omega : 0<h) pos C available short
    have crossReal : orderedPairs (r.mark h x) (fun i => ((C i).card:ℝ)) ≤ 2*shortCount G (3*h) x := by
      rw [short_eq_card G pos]; unfold orderedPairs
      have cc := Nat.cast_le (α:=ℝ) |>.mpr cross
      push_cast at cc
      simpa only [Nat.cast_ite,Nat.cast_mul,Nat.cast_zero] using cc
    have bins := r.bucket_count pos (by omega : 0<h)
    have euler := r.rank_eq (by omega : 1≤r.stationCount)
    have rank : (h:ℝ) ≤ 2*((m+1-n:ℕ):ℝ) := by exact_mod_cast (show h ≤ 2*(m+1-n) by omega)
    have costs := r.private_length_le pos
    have row : ((Row.stations r).atom.clipped V h:ℝ) = ∑ i,(p i:ℝ) := by
      change ((if V<r.stationCount ∧ 2≤r.stationCount then ∑ i,p i else 0:ℕ):ℝ) = _
      simp [rich]
    rw [row]
    have reduced : (∑ i,((C i).card:ℝ)) ≤ h + 2*lengthOn univ x + (2/h)*shortCount G (3*h) x := by
      apply (mul_le_mul_iff_right₀ hp).mp
      have cancel : (h:ℝ)*(2/h)=2 := by field_simp
      rw [mul_add,← mul_assoc,cancel]
      nlinarith only [b,crossReal,mul_le_mul_of_nonneg_right bins hp.le]
    linarith
  · change ((if V<r.stationCount ∧ 2≤r.stationCount then ∑ i,min (terminalPaths r.station i).card h else 0:ℕ):ℝ) ≤ _
    simp only [rich,ite_false,Nat.cast_zero]
    positivity

set_option backward.isDefEq.respectTransparency false in
theorem Decoration.station_moment {I : Type*} [Fintype I]
    {F : MetricFamily I} (d : Decoration F) (adm : F.Admissible) (cap : F.cycleMeasure≤volume)
    {V h : ℕ} (h2 : 2≤h) (large : h≤V) :
    ∑ p ∈ range h,d.thresholds.high V p ≤ 3*F.integratedCost+2*F.integratedRank+6 := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0<h by omega)
  rw [d.clip_thresholds]
  have (i : I) : IsFiniteMeasure (F.law i) := (adm i).1
  have per (i : I) : ((d.row i).atom.clipped V h:ℝ)*(F.law i).real Set.univ ≤
      3*(∫ x,lengthOn univ x ∂F.law i) + 2*((F.edges i+1-F.vertices i:ℕ):ℝ)*(F.law i).real Set.univ +
      (2/h)*(∫ x,shortCount (F.graph i) (3*h) x ∂F.law i) := by
    let r := d.row i
    have ge : ∀ᵐ x ∂F.law i, ((r.atom.clipped V h):ℝ) ≤
        3*lengthOn univ x + 2*((F.edges i+1-F.vertices i:ℕ):ℝ) + (2/h)*shortCount (F.graph i) (3*h) x := by
      filter_upwards [(adm i).2.2.1] with x p
      have nonneg (e) := (p e).le
      cases r with
      | stations t => exact t.point_moment h2 large nonneg
      | background _ =>
        simp only [Row.atom,AtomRow.clipped,Nat.not_lt_zero,false_and,ite_false,Nat.cast_zero]
        have Wpos : 0≤lengthOn univ x := sum_nonneg (fun e _ => nonneg e)
        rw [short_eq_card _ nonneg]; positivity
    have W := (adm i).2.2.2.const_mul (3:ℝ)
    have b := integrable_const (μ:=F.law i) (2*((F.edges i+1-F.vertices i:ℕ):ℝ))
    have ct := (short_integrable (F.graph i) (3*h) (F.law i)).const_mul (2/h)
    have result := integral_mono_ae (integrable_const _) ((W.add b).add ct) ge
    simp only [Pi.add_apply] at result
    have split := integral_add (W.add b) ct
    simp only [Pi.add_apply] at split
    rw [split,integral_add W b,integral_const_mul,integral_const_mul,
      integral_const,integral_const,smul_eq_mul,smul_eq_mul] at result
    change ((r.atom.clipped V h):ℝ)*_ ≤ _
    rw [integral_const_mul] at result
    linarith only [result]
  have total := sum_le_sum (s:=univ) fun i _ => per i
  simp only [sum_add_distrib,mul_assoc,← mul_sum] at total
  have capacity := short_capacity F adm cap (show 0≤3*(h:ℝ) by positivity)
  have cs := mul_le_mul_of_nonneg_left capacity (show 0≤2/(h:ℝ) by positivity)
  have cancel : 2/(h:ℝ)*(3*h)=6 := by field_simp; ring
  rw [cancel] at cs
  unfold MetricFamily.integratedRank MetricFamily.integratedCost
  linarith only [total,cs]

end DistinctCycleLengths.Stations
