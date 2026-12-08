module
public import DistinctCycleLengths.V2KernelLongRimIncidence

/-! A linear reference on the two endpoints suffices whenever every
physical cycle has at least 167 edges. The valences may be unbounded. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.LongRim
open Finset Mesh Mesh.Subdivision Mesh.EarCount Deletion
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n)

theorem chord_log {t : ℝ} (lo : 0≤t) (hi : t≤1) : t*Real.log 2≤Real.log (1+t) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ)∈Set.Ioi 0 by norm_num)
    (show (2:ℝ)∈Set.Ioi 0 by norm_num) (show 0≤1-t by linarith) lo (by ring)
  simp only [smul_eq_mul,mul_one,Real.log_one,mul_zero,zero_add] at h
  rwa [show 1-t+t*2=1+t by ring] at h

theorem valence_sum : (∑ v,valence G v)=2*m := by simp [valence,sum_comm,sum_incidence,mul_comm]

theorem log_vertex (z : Fin n) (low : 3≤valence G z) :
    3/2≤allowance G z/2*(valence G z*(valence G z-1)) := by
  have integer : valence G z=(degree G univ z:ℝ) := natDegree G univ z
  have h : 3≤degree G univ z := by rw [integer] at low; exact_mod_cast low
  have inc : 0≤(valence G z-3)*(valence G z-4) := by
    rcases eq_or_lt_of_le h with eq|lt
    · rw [integer,←eq];norm_num
    · have : (4:ℝ)≤valence G z := by rw [integer];exact_mod_cast lt
      exact mul_nonneg (by linarith) (by linarith)
  unfold allowance
  field_simp [show 0<valence G z-2 by linarith]
  nlinarith only [inc]

theorem log_mass (v : ∀ d,Child G d → ℝ)
    (unit : ∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1)
    (noLoop : ∀ e,(G e).1≠(G e).2) (low : ∀ z,3≤valence G z) :
    (3/2:ℝ)*n≤∑ d,∑ c,extend G d (v d) c*charge G d c := by
  have edge (d : Fin m) :
      (∑ c,extend G d (v d) c*charge G d c) =
      ∑ z,incidence G d z*(allowance G z/2*(valence G z-1)) := by
    unfold charge
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    calc
      _ = (incidence G d z*allowance G z)*(∑ c,extend G d (v d) c*visits G c z) := by
        rw [mul_sum]
        apply sum_congr rfl
        intros;ring
      _ = _ := by
        rw [child_visits G v unit]
        rcases incidence_binary G noLoop d z with h|h <;> rw [h] <;> ring
  simp only [edge]
  rw [sum_comm]
  calc
    _ = ∑ _ : Fin n,(3/2:ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      rw [←sum_mul]
      convert log_vertex G z (low z) using 1
      unfold valence
      ring

theorem reference_by_rim_and_density (hm : 2≤m) (low : ∀ z,3≤valence G z)
    (noLoop : ∀ e,(G e).1≠(G e).2) (k : ℕ) (positive : 0<k)
    (girth : ∀ c : Actual G,k≤c.val.card)
    (cost : (74101/100000:ℝ)*n≤m*(1/2-1/(k:ℝ))) : ReferenceBudget G := by
  intro v pos unit
  let u d := extend G d (v d)
  let w := deletionMean G u
  let R d c := 1+charge G d c
  have hh := unit_means G hm v pos unit
  have wp (c) : 0≤w c := hh.2.2.1 c
  have total := count_loads G w hh.2.2.2
  have mass : (k:ℝ)*(∑ c,w c)≤m := by
    rw [←total,mul_sum]
    exact sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (by exact_mod_cast girth c) (wp c))
  have logpos : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have geom (c : Actual G) :
      ((m:ℝ)-1-(∑ d∈c.valᶜ,R d c))*w c=((c.val.card:ℝ)/2-1)*w c := by
    have card : (c.valᶜ.card:ℝ)+c.val.card=m := by
      exact_mod_cast (show c.valᶜ.card+c.val.card=m by simp)
    simp only [R,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,charge_off_cycle G low]
    congr 1
    linarith
  have logs (c : Actual G) : (∑ d,u d c*charge G d c)*Real.log 2≤
      ∑ d∈c.valᶜ,u d c*Real.log (R d c) := by
    have trim : (∑ d∈c.valᶜ,u d c*charge G d c)=(∑ d,u d c*charge G d c) :=
      sum_subset (subset_univ _) (fun d _ h => by rw [show u d c=0 from hh.2.1 d c (by simpa using h),zero_mul])
    rw [←trim,sum_mul]
    apply sum_le_sum
    intro d _
    simpa [mul_assoc,R] using mul_le_mul_of_nonneg_left
      (chord_log (charge_bounds G low d c).1 (charge_bounds G low d c).2) (hh.1 d c)
  have sumLogs := sum_le_sum (s:=univ) (fun c _ => logs c)
  rw [←sum_mul,sum_comm] at sumLogs
  have credit := (mul_le_mul_of_nonneg_right (log_mass G v unit noLoop low) logpos).trans sumLogs
  have gain : (3/2:ℝ)*n*Real.log 2+(m:ℝ)/2-(∑ c,w c)≤referenceGain G u R := by
    unfold referenceGain
    change _≤∑ c,(_+(_-_)*w c)
    simp only [sum_add_distrib,geom,sub_mul,one_mul,sum_sub_distrib,div_mul_eq_mul_div,←sum_div,total]
    linarith only [credit]
  refine ⟨R,fun d c _ => by have := (charge_bounds G low d c).1;dsimp [R];linarith,?_⟩
  change _≤entropySlope*referenceGain G u R
  have numeric : (4000/1557:ℝ)*Real.log 2 ≤ (3/2)*Real.log 2+74101/100000 := by
    linarith only [Real.log_two_lt_d9]
  have localBound : (4000/1557:ℝ)*Real.log 2*n≤referenceGain G u R := by
    have p := mul_le_mul_of_nonneg_right numeric (Nat.cast_nonneg (α:=ℝ) n)
    have q : (∑ c,w c)≤m/(k:ℝ) := (le_div_iff₀ (by exact_mod_cast positive)).mpr (by linarith only [mass])
    simp only [mul_sub,mul_one_div] at cost
    linarith only [p,q,cost,gain]
  have slope := mul_le_mul_of_nonneg_left localBound entropySlope_pos.le
  have factor : entropySlope*((4000/1557:ℝ)*Real.log 2)=3398/1557 := by
    unfold entropySlope kappa
    field_simp [show Real.log 2≠0 from (Real.log_pos (by norm_num)).ne']
    norm_num
  rw [←mul_assoc,factor] at slope
  linarith only [slope,entropySlope_pos]

theorem reference_long_rim (hm : 2≤m) (low : ∀ z,3≤valence G z)
    (noLoop : ∀ e,(G e).1≠(G e).2) (girth : ∀ c : Actual G,167≤c.val.card) : ReferenceBudget G := by
  apply reference_by_rim_and_density G hm low noLoop 167 (by decide) girth
  have mlow : (3:ℝ)*n≤2*m := by
    rw [←valence_sum G]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      sum_le_sum (s:=univ) (fun z _ => low z)
  norm_num
  linarith only [mlow,Nat.cast_nonneg (α:=ℝ) n]

end
end DistinctCycleLengths.V2.TwoState.Hull.LongRim
