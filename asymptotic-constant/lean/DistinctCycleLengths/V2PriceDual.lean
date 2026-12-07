module

public import DistinctCycleLengths.V2Price
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Strong duality for the finite unit-capacity slot program. The open set
of strict improvements separates from the cone of attainable resource and
profit vectors. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset Mesh Filter Set
open scoped BigOperators Topology Classical
noncomputable section

private def bill {I : Type*} [Fintype I] (c y : I → ℝ) : ℝ := ∑ i, c i * y i

private theorem bill_mix {I : Type*} [Fintype I] (c x y : I → ℝ) (a b : ℝ) :
    bill c (a • x + b • y) = a*bill c x + b*bill c y := by
  simp only [bill,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

private theorem bill_scale {I : Type*} [Fintype I] (c x : I → ℝ) (a : ℝ) :
    bill c (a • x) = a*bill c x := by
  simpa using bill_mix c x 0 a 0

private theorem finite_dual {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (c : I → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (opt : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ j, bill (A · j) y ≤ 1) → bill c y ≤ D) :
    ∃ q : J → ℝ, (∀ j, 0 ≤ q j) ∧ (∀ i, c i ≤ ∑ j, A i j*q j) ∧ ∑ j, q j ≤ D := by
  classical
  let E := (J → ℝ) × ℝ
  let U : Set E := {v | (∀ j, v.1 j < 1) ∧ D < v.2}
  let B : Set E := {v | ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧
    (∀ j, bill (A · j) y ≤ v.1 j) ∧ v.2 ≤ bill c y}
  have uconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have mix {x y d : ℝ} (hx : x < d) (hy : y < d) : a*x+b*y < d := by
      have eq : a*d+b*d=d := by rw [← add_mul,hab,one_mul]
      rcases eq_or_lt_of_le ha with az|ap
      · have bp : 0 < b := by linarith
        linarith only [eq,add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha)
          (mul_lt_mul_of_pos_left hy bp)]
      · linarith only [eq,add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ap)
          (mul_le_mul_of_nonneg_left hy.le hb)]
    refine ⟨fun j => mix (hx.1 j) (hy.1 j), ?_⟩
    change D < a*x.2+b*y.2
    linarith only [mix (neg_lt_neg hx.2) (neg_lt_neg hy.2)]
  have uopen : IsOpen U := by
    have h : U = (⋂ j, {v : E | v.1 j < 1}) ∩ {v | D < v.2} := by ext; simp [U]
    rw [h]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt ((continuous_apply j).comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
  have bconv : Convex ℝ B := by
    rintro x ⟨u,hu,ux,pu⟩ y ⟨v,hv,vy,pv⟩ a b ha hb _
    refine ⟨a • u + b • v, fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i)), fun j => ?_, ?_⟩
    · rw [bill_mix]
      exact add_le_add (mul_le_mul_of_nonneg_left (ux j) ha) (mul_le_mul_of_nonneg_left (vy j) hb)
    · rw [bill_mix]
      exact add_le_add (mul_le_mul_of_nonneg_left pu ha) (mul_le_mul_of_nonneg_left pv hb)
  have dis : Disjoint U B := by
    apply Set.disjoint_left.mpr
    rintro v ⟨hv,hp⟩ ⟨y,hy,hyv,hpy⟩
    exact (not_le_of_gt hp) (hpy.trans (opt y hy fun j => (hyv j).trans (hv j).le))
  obtain ⟨f,u,hU,hB⟩ := geometric_hahn_banach_open uconv uopen bconv dis
  have zeroB : (0 : E) ∈ B := ⟨0,by simp,by simp [bill],by simp [bill]⟩
  have hu := hB 0 zeroB
  rw [map_zero] at hu
  have cone (v : E) (hv : v ∈ B) : 0 ≤ f v := by
    by_contra! neg
    let a := (|u|+1)/(-f v)
    have ha : 0 ≤ a := (div_pos (by positivity) (by linarith)).le
    obtain ⟨y,hy,hle,hprofit⟩ := hv
    have h := hB (a • v) ⟨a • y, fun i => mul_nonneg ha (hy i), fun j => by
      rw [bill_scale]; exact mul_le_mul_of_nonneg_left (hle j) ha, by
      rw [bill_scale]; exact mul_le_mul_of_nonneg_left hprofit ha⟩
    rw [map_smul] at h
    change u ≤ a*f v at h
    have eq : a * (-f v) = |u|+1 := div_mul_cancel₀ _ (by linarith)
    linarith [neg_abs_le u]
  let e (j : J) : E := (Pi.single j 1,0)
  let r : E := (0,1)
  let b := -(f r)
  have bpos : 0 < b := by
    have h := hU ((D+1) • r) ⟨fun j => by change (D+1)*0 < 1; simp,by change D < (D+1)*1; linarith⟩
    rw [map_smul] at h
    change (D+1)*f r < u at h
    dsimp [b]
    by_contra! nh
    nlinarith [mul_nonneg (show 0 ≤ D+1 by linarith) (show 0 ≤ f r by linarith)]
  have fe (j : J) : 0 ≤ f (e j) := by
    apply cone
    refine ⟨0,by simp,fun i => ?_,by simp [e,bill]⟩
    simp [e,bill,Pi.single_apply]
    split <;> norm_num
  have expansion (v : E) : f v = (∑ j, v.1 j * f (e j)) - v.2*b := by
    have h : v = (∑ j, v.1 j • e j) + v.2 • r := by
      ext j
      · change v.1 j = (∑ i, v.1 i • e i).1 j + v.2*0
        rw [Prod.fst_sum,Finset.sum_apply]
        change v.1 j = (∑ i, v.1 i * (Pi.single i 1 : J → ℝ) j) + v.2*0
        simp [Pi.single_apply]
      · change v.2 = (∑ i, v.1 i • e i).2 + v.2*1
        rw [Prod.snd_sum]
        change v.2 = (∑ i, v.1 i*0) + v.2*1
        simp
    calc f v = f ((∑ j, v.1 j • e j) + v.2 • r) := congrArg f h
         _ = _ := by simp [map_sum,b]
  refine ⟨fun j => f (e j)/b,fun j => div_nonneg (fe j) bpos.le,fun i => ?_, ?_⟩
  · have hrow : (A i,c i) ∈ B := by
      exact ⟨Pi.single i 1, fun j => by simp [Pi.single_apply]; split <;> norm_num,
        fun j => by simp [bill,Pi.single_apply],by simp [bill,Pi.single_apply]⟩
    have h := cone _ hrow
    rw [expansion] at h
    simp only [← mul_div_assoc,← sum_div,le_div_iff₀ bpos]
    linarith
  · have approx : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), (1-ε)*(∑ j, f (e j)) - (D+ε)*b ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have h := hU ((fun _ => 1-ε),D+ε) ⟨fun _ => by linarith,by linarith⟩
      rw [expansion,← mul_sum] at h
      exact h.le.trans hu
    have ht : Continuous (fun ε : ℝ => (1-ε)*(∑ j, f (e j)) - (D+ε)*b) := by fun_prop
    have h := le_of_tendsto (ht.continuousWithinAt (x := 0) (s := Ioi 0)) approx
    simp only [sub_zero,one_mul,add_zero] at h
    rw [← sum_div,div_le_iff₀ bpos]
    linarith

private def rowProfit {k : ℕ} (b : MeshBlock k) : ℝ :=
  2*(blockRank b : ℝ) - (blockEdges b : ℝ)/k

private theorem profit_bill {k : ℕ} (hk : 0 < k) (y : MeshBlock k → ℝ) :
    bill rowProfit y = k*objective blockRank blockEdges k y := by
  have kp : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [bill,objective,mul_sum]
  apply sum_congr rfl
  intro b _
  dsimp only [rowProfit]
  field_simp

/-- Every feasible dual pays the maximizing primal packing. -/
theorem slotDual_weak {k : ℕ} (hk : 0 < k) {z : Slots k → ℝ}
    (hz : SlotDualFeasible k z) : (k:ℝ)*meshValue k ≤ ∑ j, z j := by
  obtain ⟨y,hy,hm⟩ := meshValue_attained k
  rw [← hm,← profit_bill hk]
  calc
    bill rowProfit y ≤ ∑ b, (∑ j, (multiplicity b j : ℝ)*z j)*y b :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hz.2 b) (hy.1 b)
    _ = ∑ j, slotLoad Mesh.multiplicity y j*z j := by
      dsimp only [slotLoad]
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ j, z j := sum_le_sum fun j _ => by
      simpa using (mul_le_mul_of_nonneg_right (hy.2 j) (hz.1 j))

/-- The finite graph catalogue has an optimal nonnegative slot dual. -/
theorem exists_optimal_slot_dual {k : ℕ} (hk : 0 < k) :
    ∃ z : Slots k → ℝ, SlotDualFeasible k z ∧ ∑ j, z j = k*meshValue k := by
  obtain ⟨u,_,hm⟩ := exists_maximizer (@multiplicity k) catalogue_uses_slot blockRank blockEdges k
  have max' (y : MeshBlock k → ℝ) (hy : y ∈ feasible multiplicity) :
      objective blockRank blockEdges k y ≤ meshValue k :=
    le_csSup ⟨_,fun _ ⟨v,hv,h⟩ => h ▸ hm v hv⟩ (Set.mem_image_of_mem _ hy)
  have opt (y : MeshBlock k → ℝ) (hn : ∀ i, 0 ≤ y i) (hl : ∀ j, bill (fun i => (multiplicity i j : ℝ)) y ≤ 1) :
      bill rowProfit y ≤ k*meshValue k := by
    rw [profit_bill hk]
    exact mul_le_mul_of_nonneg_left (max' y ⟨hn,hl⟩) (Nat.cast_nonneg _)
  have hD := opt 0 (by simp) (by simp [bill])
  simp only [bill,Pi.zero_apply,mul_zero,sum_const_zero] at hD
  obtain ⟨z,hz,rows,area⟩ := finite_dual (fun i j => (multiplicity i j : ℝ)) rowProfit hD opt
  exact ⟨z,⟨hz,rows⟩,le_antisymm area (slotDual_weak hk ⟨hz,rows⟩)⟩

/-- At every positive mesh size an actual finite price has the exact mesh
area plus the zero-clock charge, and covers the entire bounded-block class. -/
theorem exists_mesh_poisson_price {k : ℕ} (hk : 0 < k) :
    ∃ z : Slots k → ℝ, SlotDualFeasible k z ∧ Continuous (poissonPrice k z) ∧
      MeasureTheory.IntegrableOn (poissonPrice k z) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), poissonPrice k z t) = meshValue k + 2/k ∧
      ∀ {m n : ℕ}, 0 < n → ∀ G : Edges m n, Mesh.BlockSplit.BoundedBlocks G k →
        ∀ l : Fin m → ℝ, (∀ e, 0 < l e) →
          2*((m+1-n:ℕ):ℝ) - MetricFamily.lengthOn univ l ≤
            ∑ C ∈ cycles G, poissonPrice k z (MetricFamily.lengthOn C l) := by
  obtain ⟨z,hz,heq⟩ := exists_optimal_slot_dual hk
  obtain ⟨hi,ha⟩ := poissonPrice_integral hk z
  refine ⟨z,hz,poissonPrice_continuous k z,hi,?_,fun hn G hb l hl => poissonPrice_cover hk hn G hb l hl hz⟩
  rw [ha,heq,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]


end
end DistinctCycleLengths.V2
