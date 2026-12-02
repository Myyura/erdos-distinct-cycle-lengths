module
public import DistinctCycleLengths.StationInventory
public import DistinctCycleLengths.RateLogScale

/-! Quantitative testing of an ordinary station packet. The threshold
on the largest station depends only on the chosen rank and count tests. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Filter Mesh Mesh.EarCount
open scoped Classical Topology

private theorem choose_bound (p : ℕ) : ((p.choose 2:ℕ):ℝ) ≤ (p:ℝ)^2/2 := by
  rw [Nat.choose_two_right]
  have div := Nat.div_mul_le_self (p*(p-1)) 2
  have raw := (Nat.mul_le_mul_left p (Nat.sub_le p 1))
  have le : (p*(p-1)/2)*2 ≤ p*p := div.trans raw
  exact (by exact_mod_cast le : ((p*(p-1)/2:ℕ):ℝ)*2 ≤ (p:ℝ)*p) |> fun h => by linarith only [h]

theorem internal_budget {I : Type*} [Fintype I] (p q : I → ℕ) {k ε : ℝ}
    (qmax : ∀ i, q i ≤ (p i).choose 2) (individual : ∀ i, (p i:ℝ) ≤ ε*k)
    (total : (∑ i,(p i:ℝ)) ≤ k) (e0 : 0≤ε) (k0 : 0≤k) :
    (∑ i,(q i:ℝ)) ≤ ε*k^2/2 := by
  have row (i) : (q i:ℝ) ≤ (p i:ℝ)*(ε*k/2) := by
    have h := (Nat.cast_le.mpr (qmax i) : (q i:ℝ) ≤ _).trans (choose_bound _)
    nlinarith only [h,mul_le_mul_of_nonneg_left (individual i) (Nat.cast_nonneg (α:=ℝ) (p i))]
  have sum := sum_le_sum (s:=univ) fun i _ => row i
  rw [← sum_mul] at sum
  nlinarith only [sum,mul_le_mul_of_nonneg_right total (show 0≤ε*k/2 by positivity)]

theorem total_packet_bound {k p n : ℕ} {I ε : ℝ} (hk : 8 ≤ (k:ℝ)) (ep : ε ≤ 1/4)
    (internal : I ≤ ε*(k:ℝ)^2/2) (paths : p ≤ k)
    (family : (n:ℝ) ≤ I+1+p+(p.choose 2:ℕ)) : n ≤ k^2 := by
  have p0 : 0≤(p:ℝ) := Nat.cast_nonneg _
  have h : (p:ℝ)≤k := by exact_mod_cast paths
  have square := pow_le_pow_left₀ p0 h 2
  have pos : 0≤(k:ℝ) := Nat.cast_nonneg _
  have num : (n:ℝ) ≤ (k:ℝ)^2 := by
    nlinarith only [family,internal,choose_bound p,square,h,hk,
      mul_le_mul_of_nonneg_right hk pos,mul_le_mul_of_nonneg_right ep (sq_nonneg (k:ℝ))]
  exact_mod_cast num

theorem low_rank_thresholds {B c : ℝ} (bp : 0<B) (cp : 0<c) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1/4 ∧ ∀ᶠ k : ℕ in atTop, 1<(k:ℝ) ∧
      ∀ {p n : ℕ} {I r : ℝ}, I≤ε*(k:ℝ)^2/2 → r≤B*Real.log k →
        (p:ℝ) ≤ 4*B*Real.log 2*ε*k+2*r*Real.sqrt k →
        (n:ℝ) ≤ I+1+p+(p.choose 2:ℕ) → (n:ℝ)<c*(k:ℝ)^2 := by
  let t := min 1 (c/8)
  let d := max 1 (8*B*Real.log 2)
  let ε := min (1/4) (t/d)
  have tp : 0<t := lt_min zero_lt_one (by positivity)
  have t1 : t≤1 := min_le_left ..
  have tc : t≤c/8 := min_le_right ..
  have d1 : 1≤d := le_max_left ..
  have d2 : 8*B*Real.log 2≤d := le_max_right ..
  have dp : 0<d := zero_lt_one.trans_le d1
  have ep : 0<ε := lt_min (by norm_num) (div_pos tp dp)
  have em : ε≤t/d := min_le_right ..
  have et : ε≤t := em.trans (div_le_self tp.le d1)
  have term : 8*B*Real.log 2*ε ≤ t := by
    have a := (le_div_iff₀ dp).mp em
    nlinarith only [a,mul_le_mul_of_nonneg_right d2 ep.le]
  let a := t/(8*B)
  have ap : 0<a := div_pos tp (by positivity)
  have root := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have small := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp root
  simp only [pow_one,one_mul,add_zero] at small
  refine ⟨ε,ep,min_le_left ..,?_⟩
  filter_upwards [small.eventually_lt_const ap,tendsto_natCast_atTop_atTop.eventually_ge_atTop (4/t),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2:ℝ)] with k logSmall size k2
  have kp : 0<(k:ℝ) := by linarith only [k2]
  have sp := Real.sqrt_pos.mpr kp
  have squ := Real.sq_sqrt kp.le
  change Real.log (Real.sqrt k)/Real.sqrt k < a at logSmall
  rw [Real.log_sqrt kp.le] at logSmall
  have sm := (div_lt_iff₀ sp).mp logSmall
  have ea : (8*B)*a=t := by dsimp [a]; field_simp
  have sm' : 4*B*Real.log k ≤ t*Real.sqrt k := by
    nlinarith only [mul_le_mul_of_nonneg_left sm.le (show 0≤8*B by positivity),congrArg (fun x:ℝ => x*Real.sqrt k) ea]
  have correction : 1+(k:ℝ) ≤ t*(k:ℝ)^2 := by
    have z := (div_le_iff₀ tp).mp size
    nlinarith only [mul_le_mul_of_nonneg_right z kp.le,k2]
  refine ⟨by linarith only [k2],?_⟩
  intro p n I r hi hr hp hn
  have pc : (p:ℝ) ≤ t*k := by
    nlinarith only [hp,mul_le_mul_of_nonneg_right hr sp.le,mul_le_mul_of_nonneg_right sm' sp.le,
      mul_le_mul_of_nonneg_right term kp.le,congrArg (fun z:ℝ => t*z) squ]
  have pk := pc.trans (by simpa using mul_le_mul_of_nonneg_right t1 kp.le)
  have sq : (p:ℝ)^2 ≤ t*(k:ℝ)^2 := by nlinarith only [mul_le_mul pc pk (Nat.cast_nonneg (α:=ℝ) p) (mul_nonneg tp.le kp.le)]
  have pk' : (p:ℝ)≤k := pk
  have pos := sq_pos_of_pos kp
  nlinarith only [hi,hn,choose_bound p,sq,correction,pk',mul_le_mul_of_nonneg_right et pos.le,
    mul_le_mul_of_nonneg_right tc pos.le,mul_pos cp pos]

end DistinctCycleLengths.Stations
