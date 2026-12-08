module
public import DistinctCycleLengths.V2KernelPayment
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Deletion averaging for the irreducible-kernel entropy source.  A
cycle with k real edges is absent from its k deletion children. The
entropy tangent at its reconstructed weight keeps this saving. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Real Finset Mesh
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def entropySlope : ℝ := kappa / log 2
theorem entropySlope_pos : 0<entropySlope := div_pos (by norm_num [kappa]) (log_pos (by norm_num))

theorem log_tangent {u x : ℝ} (u0 : 0≤u) (xp : 0<x) :
    u*log x+u-x ≤ u*log u := by
  rcases eq_or_lt_of_le u0 with e|up
  · rw [←e]; simp [xp.le]
  · have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos xp up)) up.le
    rw [log_div xp.ne' up.ne'] at t
    simp only [mul_sub,mul_div_cancel₀ _ up.ne',mul_one] at t
    linarith only [t]

theorem source_tangent {u x : ℝ} (u0 : 0≤u) (xp : 0<x) :
    entropyValue u ≤ ((8/3-kappa)-entropySlope*(log x+1))*u+entropySlope*x := by
  have e := mul_le_mul_of_nonneg_left (log_tangent u0 xp) entropySlope_pos.le
  unfold entropyValue
  change _ ≤ _ + entropySlope*x
  have eq : kappa*u*log u/log 2=entropySlope*(u*log u) := by unfold entropySlope;ring
  rw [eq]
  linarith only [e]

/-- This tangent estimate uses only the number of deletion children that
can contain the given cycle. It also covers zero reconstructed weight. -/
theorem source_sum {ι : Type} (S : Finset ι) (u : ι → ℝ) (hu : ∀ i∈S,0≤u i)
    {D x : ℝ} (dp : 0<D) (balance : ∑ i∈S,u i=D*x) :
    (∑ i∈S,entropyValue (u i)) + entropySlope*(D-S.card)*x ≤ D*entropyValue x := by
  have sumpos := sum_nonneg hu
  have xp : 0≤x := nonneg_of_mul_nonneg_right (balance ▸ sumpos) dp
  rcases eq_or_lt_of_le xp with z|strict
  · subst x
    have each : ∀ i∈S,u i=0 := (sum_eq_zero_iff_of_nonneg hu).mp (by simpa using balance)
    rw [sum_eq_zero (fun i hi => by rw [each i hi]; simp [entropyValue])]
    simp [entropyValue]
  · have t := sum_le_sum (fun i hi => source_tangent (hu i hi) strict)
    rw [sum_add_distrib,←mul_sum,balance,sum_const,nsmul_eq_mul] at t
    have eq : kappa*x*log x/log 2=entropySlope*(x*log x) := by unfold entropySlope;ring
    calc
      _ ≤ (((8/3-kappa)-entropySlope*(log x+1))*(D*x)+S.card*(entropySlope*x))+
           entropySlope*(D-S.card)*x := add_le_add_left t _
      _ = _ := by unfold entropyValue; rw [eq]; ring

variable {m n : ℕ} (G : Edges m n)
abbrev Actual := ↥(cycles G)

def deletionMean (u : Fin m → Actual G → ℝ) (c : Actual G) := (∑ e,u e c)/((m:ℝ)-1)

theorem deletion_mean_balance (u : Fin m → Actual G → ℝ) (enough : 2≤m) (c : Actual G) :
    ∑ e,u e c=((m:ℝ)-1)*deletionMean G u c := by
  unfold deletionMean
  have nz : (m:ℝ)-1≠0 := by exact_mod_cast (by omega : (m:ℤ)-1≠0)
  field_simp

theorem deletion_load (u : Fin m → Actual G → ℝ) (enough : 2≤m)
    (zero : ∀ e c,e∈c.val → u e c=0)
    (unit : ∀ d e,d≠e → (∑ c,if e∈c.val then u d c else 0)=1) (e : Fin m) :
    (∑ c,if e∈c.val then deletionMean G u c else 0)=1 := by
  have row (c : Actual G) : (if e∈c.val then deletionMean G u c else 0)=
      (∑ d,if e∈c.val then u d c else 0)/((m:ℝ)-1) := by by_cases h:e∈c.val <;> simp [h,deletionMean]
  simp_rw [row]
  rw [←sum_div,sum_comm,←sum_erase_add _ _ (mem_univ e)]
  have away (d : Fin m) (hd : d∈univ.erase e) := unit d e (mem_erase.mp hd).1
  rw [sum_congr rfl away]
  have atE : (∑ c,if e∈c.val then u e c else 0)=0 := sum_eq_zero fun c _ =>
    by by_cases h:e∈c.val <;> simp [h,zero]
  rw [atE,add_zero,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one,div_self (by exact_mod_cast (by omega : (m:ℤ)-1≠0))]

theorem deletion_entropy (u : Fin m → Actual G → ℝ) (enough : 2≤m)
    (pos : ∀ e c,0≤u e c) (zero : ∀ e c,e∈c.val → u e c=0) :
    (∑ e, ∑ c,entropyValue (u e c)) +
      entropySlope*(∑ c, ((c.val.card:ℝ)-1)*deletionMean G u c) ≤
        ((m:ℝ)-1)*∑ c,entropyValue (deletionMean G u c) := by
  have each (c : Actual G) :
      (∑ e,entropyValue (u e c))+entropySlope*((c.val.card:ℝ)-1)*deletionMean G u c ≤
      ((m:ℝ)-1)*entropyValue (deletionMean G u c) := by
    have support (f : ℝ → ℝ) (fz : f 0=0) :
        (∑ e∈c.valᶜ,f (u e c))=∑ e,f (u e c) := by
      apply sum_subset (subset_univ _)
      intro e _ miss
      rw [zero e c (by simpa using miss),fz]
    have idn : ((m:ℝ)-1)-(c.valᶜ.card:ℝ)=c.val.card-1 := by
      have eq := card_add_card_compl c.val
      rw [Fintype.card_fin] at eq
      exact_mod_cast (by omega : ((m:ℤ)-1)-(c.valᶜ.card:ℤ)=c.val.card-1)
    have b := source_sum c.valᶜ (fun e => u e c) (fun e _ => pos e c)
      (show 0<((m:ℝ)-1) by exact_mod_cast (by omega : 0<(m:ℤ)-1))
      ((support id rfl).trans (deletion_mean_balance G u enough c))
    rw [idn,support entropyValue (by simp [entropyValue])] at b
    exact b
  have b := sum_le_sum (s:=univ) (fun c _ => each c)
  simp only [sum_add_distrib,←mul_sum,mul_assoc] at b
  rwa [sum_comm] at b

theorem count_loads (w : Actual G → ℝ)
    (unit : ∀ e : Fin m,(∑ c,if e∈c.val then w c else 0)=1) :
    (∑ c,(c.val.card:ℝ)*w c)=m := by
  have sum := sum_congr (s₁:=univ) rfl (fun e _ => unit e)
  rw [sum_comm] at sum
  simpa [sum_ite] using sum

/-- If every participating cycle has at least three edges and m≥3(n−1),
the deleted children pay the parent's full rank. Only the actual sparse
child sources enter the hypotheses. -/
theorem dense_deletion (u : Fin m → Actual G → ℝ) (enough : 2≤m) (nv : 1≤n)
    (pos : ∀ e c,0≤u e c) (zero : ∀ e c,e∈c.val → u e c=0)
    (unit : ∀ d e,d≠e → (∑ c,if e∈c.val then u d c else 0)=1)
    (child : ∀ d, 2*((m:ℝ)-n)≤alpha*∑ c,entropyValue (u d c))
    (girth : ∀ c : Actual G,3≤c.val.card) (density : 3*((n:ℝ)-1)≤m) :
    2*((m:ℝ)-n+1)≤alpha*∑ c,entropyValue (deletionMean G u c) := by
  let w := deletionMean G u
  have dp : 0<((m:ℝ)-1) := by exact_mod_cast (by omega : 0<(m:ℤ)-1)
  have wp (c : Actual G) : 0≤w c := div_nonneg (sum_nonneg fun e _ => pos e c) dp.le
  have cnt := count_loads G w (deletion_load G u enough zero unit)
  have mass : 3*(∑ c,w c)≤(m:ℝ) := by
    rw [←cnt,mul_sum]
    apply sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast girth c) (wp c)
  have gainSum : (∑ c, ((c.val.card:ℝ)-1)*w c)=(m:ℝ)-∑ c,w c := by
    simp only [sub_mul,one_mul,sum_sub_distrib,cnt]
  have entropy := deletion_entropy G u enough pos zero
  change _ + entropySlope*(∑ c, ((c.val.card:ℝ)-1)*w c) ≤ ((m:ℝ)-1)*(∑ c,entropyValue (w c)) at entropy
  rw [gainSum] at entropy
  have alphaPos : 0<alpha := by norm_num [alpha,beta,kappa]
  have slope : 1≤alpha*entropySlope := by
    have logpos := log_pos (by norm_num : 1<(2:ℝ))
    have eq : alpha*entropySlope=beta/log 2 := by
      unfold alpha entropySlope kappa
      ring
    rw [eq]
    apply (le_div_iff₀ logpos).mpr
    unfold beta
    linarith only [log_two_lt_d9]
  have reserve : 2*((n:ℝ)-1)≤(m:ℝ)-∑ c,w c := by linarith only [mass,density]
  have nn : 0≤(m:ℝ)-∑ c,w c := by
    have nat : (1:ℝ)≤n := by exact_mod_cast nv
    linarith only [reserve,nat]
  have added := mul_le_mul_of_nonneg_right slope nn
  have children := sum_le_sum (s:=univ) (fun d _ => child d)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at children
  have h := mul_le_mul_of_nonneg_left entropy alphaPos.le
  apply le_of_mul_le_mul_left (a := ((m:ℝ)-1)) _ dp
  change ((m:ℝ)-1)*(2*((m:ℝ)-n+1)) ≤ ((m:ℝ)-1)*(alpha*∑ c,entropyValue (w c))
  nlinarith only [h,children,added,reserve]

/-- The exact nonlinear information gain retained by deletion averaging.
Zero child and zero parent weights contribute zero under Lean's real log. -/
theorem deletion_entropy_identity (u : Fin m → Actual G → ℝ) (enough : 2≤m)
    (pos : ∀ d c,0≤u d c) :
    ((m:ℝ)-1)*(∑ c,entropyValue (deletionMean G u c)) =
      (∑ d,∑ c,entropyValue (u d c))+
        entropySlope*(∑ c,∑ d,(u d c)*log ((u d c)/deletionMean G u c)) := by
  let w := deletionMean G u
  have each (c : Actual G) : ((m:ℝ)-1)*entropyValue (w c)=
      (∑ d,entropyValue (u d c))+entropySlope*∑ d,(u d c)*log ((u d c)/w c) := by
    have balance : (∑ d,u d c)=((m:ℝ)-1)*w c := deletion_mean_balance G u enough c
    by_cases emp : w c=0
    · have all := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun d _ => pos d c)).mp (by simpa [emp] using balance)
      simp [emp,fun d => all d (mem_univ d),entropyValue]
    · have divlaw (d) : u d c*log (u d c/w c)=u d c*log (u d c)-(u d c)*log (w c) := by
        by_cases z : u d c=0
        · simp [z]
        · rw [log_div z emp,mul_sub]
      have form (z : ℝ) : entropyValue z=(8/3-kappa)*z-entropySlope*(z*log z) := by
        unfold entropyValue entropySlope;ring
      simp only [form,divlaw,sum_sub_distrib,←mul_sum,←sum_mul,balance]
      ring
  rw [mul_sum]
  conv_rhs => lhs; rw [sum_comm]
  simp_rw [←mul_sum]
  have eq := sum_congr (s₁:=univ) rfl (fun c _ => each c)
  simpa only [sum_add_distrib,←mul_sum] using eq

/-- In a cubic graph this first-order bound alone is too small, even with
the upper bound m for the incidence saving. The nonlinear gain or the
structural child bonuses must supply the remainder. -/
theorem cubic_tangent_gap {m n : ℕ} (large : 7≤n) (cubic : 2*m=3*n) :
    alpha*entropySlope*(m:ℝ) < 2*((n:ℝ)-1) := by
  have logpos := log_pos (by norm_num : 1<(2:ℝ))
  have eq : alpha*entropySlope=beta/log 2 := by unfold alpha entropySlope kappa; ring
  have val : alpha*entropySlope < 113/100 := by
    rw [eq]
    apply (div_lt_iff₀ logpos).mpr
    unfold beta
    linarith only [log_two_gt_d9]
  have rank : 2*(m:ℝ)=3*n := by exact_mod_cast cubic
  have vertices : (7:ℝ) ≤ n := by exact_mod_cast large
  have poss : (0:ℝ)<m := by linarith only [rank,vertices]
  have prod := mul_lt_mul_of_pos_right val poss
  linarith only [prod,rank,vertices]

end
end DistinctCycleLengths.V2.TwoState.Hull
