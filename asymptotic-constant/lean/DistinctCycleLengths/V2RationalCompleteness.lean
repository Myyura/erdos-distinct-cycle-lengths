module
public import DistinctCycleLengths.V2RationalCapacity

/-! Theorem 5.4. Approximation by feasible finite rational tables, with a
common scale interval and with no increase in cost. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset MeasureTheory Set Filter
open MetricFamily Mesh.Poisson Rounding
open scoped Classical ENNReal
noncomputable section

/-- All rows use the same rational interval, including when the table is
empty. The capacity condition uses the actual cycle-length measure. -/
structure CommonTable where
  I : Type
  index : Fintype I
  rs : I → RationalRow
  common : ∃ u v : ℚ, ∀ i, (rs i).u = u ∧ (rs i).v = v
  capacity : @cycleMeasure I index (tableFamily rs) ≤ volume

attribute [instance] CommonTable.index

def CommonTable.rank (T : CommonTable) : ℚ := ∑ i, (T.rs i).rank
def CommonTable.cost (T : CommonTable) : ℚ := ∑ i, (T.rs i).cost

private theorem choose_discount {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ d : ℚ, 0<d ∧ d<1 ∧ R-ε/2 < (discount d : ℝ)*R := by
  obtain ⟨d,h0,h1⟩ := exists_rat_btwn (show (0:ℝ) < min 1 (ε/(4*(R+1))) from
    lt_min zero_lt_one (by positivity))
  have hd : 0 < d := by exact_mod_cast h0
  have hd' : d < 1 := by exact_mod_cast h1.trans_le (min_le_left _ _)
  refine ⟨d,hd,hd',?_⟩
  have hi := (lt_div_iff₀ (by positivity : (0:ℝ)<4*(R+1))).mp (h1.trans_le (min_le_right _ _))
  have he : (1-(discount d:ℝ)) ≤ 2*(d:ℝ) := by
    simp only [discount,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_one]
    apply (sub_le_iff_le_add).mpr
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (d:ℝ)]
  linarith [mul_le_mul_of_nonneg_right he hR]

private theorem finite_approximation {I : Type} [Fintype I] (F : MetricFamily I)
    (adm : F.Admissible) (cap : F.cycleMeasure ≤ volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : CommonTable, F.integratedRank-ε ≤ (T.rank:ℝ) ∧ (T.cost:ℝ) ≤ F.integratedCost := by
  let k (i : I) : ℝ := ((F.edges i+1-F.vertices i : ℕ):ℝ)
  have kn (i : I) : 0 ≤ k i := Nat.cast_nonneg _
  have rank_nn : 0 ≤ F.integratedRank := sum_nonneg fun i _ => mul_nonneg (kn i) measureReal_nonneg
  obtain ⟨d,hd,hd',rank_budget⟩ := choose_discount rank_nn hε
  let b := 1+d^2
  have hb : 1<b := by unfold b; linarith [sq_pos_of_pos hd]
  let K := ∑ i, k i
  have hK : 0 ≤ K := sum_nonneg fun i _ => kn i
  let η := ε/(2*(K+1))
  have hη : 0 < η := by unfold η; positivity
  have select (i : I) := by
    have := (adm i).1
    exact finite_rational_masses (F.law i) (adm i).2.2.1 hb hη
  choose S w h using select
  have hw (i : I) (a) := (h i).1 a
  let rs := rows F adm d hd hd' S w (fun i a => (hw i a).1)
  let T : CommonTable := ⟨_,inferInstance,rs,⟨1-d,1,fun _ => ⟨rfl,rfl⟩⟩,
    rows_capacity F adm d hd hd' S w _ cap (fun i a => (hw i a).2)⟩
  have hp : (0:ℝ) ≤ (discount d:ℝ) := by exact_mod_cast (discount_pos hd hd').le
  have hle : (discount d:ℝ) ≤ 1 := by exact_mod_cast discount_le_one hd
  refine ⟨T,?_,?_⟩
  · let A := ∑ i, k i*(∑ a ∈ S i, (w i a:ℝ))
    have rank_eq : (T.rank:ℝ) = (discount d:ℝ)*A := by
      change (↑(∑ j : (i : I) × ↥(S i), (rs j).rank) : ℝ) = _
      simp only [rs,rows,row,RationalRow.rank,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Fintype.sum_sigma]
      unfold A k
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sum_coe_sort (S i) (fun a => ((F.edges i+1-F.vertices i : ℕ):ℝ)*((discount d:ℝ)*(w i a:ℝ)))]
      simp only [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    have lost : F.integratedRank-K*η ≤ A := by
      unfold integratedRank K A
      rw [sum_mul,← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      exact (show k i * (F.law i).real univ - k i * η = k i*((F.law i).real univ-η) by ring).trans_le
        (mul_le_mul_of_nonneg_left (h i).2.le (kn i))
    have η_budget : K*η ≤ ε/2 := by
      unfold η
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [rank_eq]
    have h₁ := mul_le_mul_of_nonneg_left lost hp
    have h₂ := mul_le_mul_of_nonneg_left η_budget hp
    nlinarith [mul_le_mul_of_nonneg_right hle (le_of_lt (half_pos hε))]
  · change (↑(∑ j : (i : I) × ↥(S i), (rs j).cost) : ℝ) ≤ ∑ i, ∫ x, lengthOn univ x ∂F.law i
    rw [Rat.cast_sum,Fintype.sum_sigma]
    apply sum_le_sum
    intro i _
    have := (adm i).1
    apply le_trans _ (cost_of_boxes (F.law i) (adm i).2.2.1 (adm i).2.2.2 hb (S i))
    rw [← sum_coe_sort (S i) (fun a => (F.law i).real (box b a) * lengthOn univ (fun e => (↑(b^a e):ℝ)))]
    apply sum_le_sum
    intro a _
    have L : (↑((rs ⟨i,a⟩).length univ) : ℝ) = baseLength d a.val univ := by
      change (↑(∑ e : Fin (F.edges i), ((1+d^2:ℚ)^a.val e)) : ℝ) = _
      unfold baseLength lengthOn
      rw [Rat.cast_sum]
    have hL : 0 ≤ baseLength d a.val univ := by
      unfold baseLength lengthOn
      exact sum_nonneg fun e _ => by push_cast; positivity
    unfold RationalRow.cost
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,L]
    change ((↑(discount d * w i a.val):ℝ)*((↑(1-d:ℚ)+(↑(1:ℚ):ℝ))/2))*_ ≤ _*_
    simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    apply mul_le_mul_of_nonneg_right _ hL
    calc
      _ ≤ (discount d:ℝ)*(w i a.val:ℝ)*1 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp (by exact_mod_cast (hw i a.val).1))
        linarith [show (0:ℝ)<d by exact_mod_cast hd]
      _ ≤ _ := by
        rw [mul_one]
        exact (mul_le_of_le_one_left (by exact_mod_cast (hw i a.val).1) hle).trans (hw i a.val).2

theorem theorem_5_4 {R M ε : ℝ} (h : PackingAchieves R M) (hε : 0 < ε) :
    ∃ T : CommonTable, R-ε ≤ (T.rank:ℝ) ∧ (T.cost:ℝ) ≤ M := by
  obtain ⟨I,_,F,adm,_,cap,hr,hc⟩ := h
  obtain ⟨s,near⟩ := (hr.eventually_const_lt (sub_lt_self _ (half_pos hε))).exists
  let H := finitePart F s
  obtain ⟨T,rank,cost⟩ := finite_approximation H (fun i => adm i.val)
    ((Mesh.Cutoff.finitePart_cycle_le F s).trans cap) (half_pos hε)
  have rank' : R-ε/2 < H.integratedRank := by
    change R-ε/2 < ∑ i : ↥s, typeRank F i.val
    rw [sum_coe_sort]
    exact near
  have cost' : H.integratedCost ≤ M := by
    change (∑ i : ↥s, typeCost F i.val) ≤ M
    rw [sum_coe_sort]
    exact sum_le_hasSum _ (fun i _ => integral_nonneg_of_ae ((adm i).2.2.1.mono
      fun x hx => sum_nonneg (fun e _ => (hx e).le))) hc
  exact ⟨T,by linarith,cost.trans cost'⟩

def rationalTableProfits : Set ℝ := {p | ∃ T : CommonTable, p = 2*(T.rank:ℝ)-(T.cost:ℝ)}

theorem rational_table_value : IsLUB rationalTableProfits (sharpCoefficient^2) := by
  constructor
  · rintro p ⟨T,rfl⟩
    exact packing_profit_le (table_achieves T.rs T.capacity)
  · intro u hu
    apply proposition_5_1.1.2
    rintro p ⟨R,M,h,rfl⟩
    by_contra! bad
    let ε := (2*R-M-u)/4
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨T,rank,cost⟩ := theorem_5_4 h hε
    have bound := hu (show 2*(T.rank:ℝ)-(T.cost:ℝ) ∈ rationalTableProfits from ⟨T,rfl⟩)
    dsimp [ε] at rank
    linarith

end
end DistinctCycleLengths.V2
