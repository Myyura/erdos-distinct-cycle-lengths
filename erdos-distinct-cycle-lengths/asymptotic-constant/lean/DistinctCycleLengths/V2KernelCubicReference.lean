module
public import DistinctCycleLengths.V2KernelCubicJointLoad
public import DistinctCycleLengths.V2LogInterval

/-! For a cubic parent an outgoing edge at each endpoint measures its
complete surviving incidence. Distinguishing the two arms improves the
endpoint reference bound on every cycle of length at least thirteen. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.LongRim
open Finset Mesh Mesh.EarCount Deletion
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n)

def cubicReference (d : Fin m) (c : Actual G) : ℝ :=
  1+(7/10)*(visits G c (G d).1+visits G c (G d).2)

private theorem cubic_log_numbers :
    0≤2*Real.log (17/10)-Real.log (12/5) ∧
    (4000/1557:ℝ)*Real.log 2 ≤ (3/2)*(Real.log (17/10)+Real.log (12/5)/2+3/10-1/13) := by
  have mono := Real.log_le_log (by norm_num : 0<(12/5:ℝ)) (by norm_num : (12/5:ℝ)≤(17/10)^2)
  rw [Real.log_pow] at mono
  have a := (unitLog_bounds (17/10) (by norm_num) 3).1
  have b := (unitLog_bounds (12/5) (by norm_num) 3).1
  norm_num [unitLogLower,logPartial,Finset.sum_range_succ] at a b
  constructor <;> linarith only [mono,a,b,Real.log_two_lt_d9]

private theorem cubic_log_identity (d : Fin m) (c : Actual G) :
    Real.log (cubicReference G d c)=Real.log (17/10)*(visits G c (G d).1+visits G c (G d).2)-
      (2*Real.log (17/10)-Real.log (12/5))*visits G c (G d).1*visits G c (G d).2 := by
  rcases visits_binary G c (G d).1 with hx|hx <;> rcases visits_binary G c (G d).2 with hy|hy <;>
    norm_num [cubicReference,hx,hy]
  ring

def OppositeArms : Prop :=
  ∀ d : Fin m,∃ f g : Survives d,incidence G f.val (G d).1=1 ∧ incidence G g.val (G d).2=1 ∧
    ∃ S : Finset (Survives d),Circulation (erased G d) S ∧ f∈S ∧ g∉S

theorem cubic_child_log_at (v : ∀ d,Child G d → ℝ)
    (unit : ∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1)
    (odd : ChildCharacters G v) (arms : OppositeArms G)
    (noLoop : ∀ e,(G e).1≠(G e).2) (d : Fin m) (cx : valence G (G d).1=3) (cy : valence G (G d).2=3) :
    Real.log (17/10)+Real.log (12/5)/2≤∑ c,extend G d (v d) c*Real.log (cubicReference G d c) := by
  obtain ⟨f,g,fx,gy,sep⟩ := arms d
  let u := extend G d (v d)
  let a := Real.log (17/10)
  let b := Real.log (12/5)
  have lx : (∑ c,u c*visits G c (G d).1)=1 := by
    rw [child_visits G v unit,cx]
    norm_num [incidence,Ne.symm (noLoop d)]
  have ly : (∑ c,u c*visits G c (G d).2)=1 := by
    rw [child_visits G v unit,cy]
    norm_num [incidence,noLoop d]
  have both := cubic_joint_at G v d f g (unit d) odd sep cx cy noLoop fx gy
  change (∑ c,u c*_*_)≤1/2 at both
  have exactRow (c : Actual G) : u c*Real.log (cubicReference G d c)=
      a*(u c*visits G c (G d).1)+a*(u c*visits G c (G d).2)-
      (2*a-b)*(u c*visits G c (G d).1*visits G c (G d).2) := by
    rw [cubic_log_identity];dsimp [a,b];ring
  change a+b/2 ≤ ∑ c,u c*_
  simp only [exactRow,sum_sub_distrib,sum_add_distrib,←mul_sum,lx,ly,mul_one]
  have non : 0≤2*a-b := cubic_log_numbers.1
  linarith only [mul_le_mul_of_nonneg_left both non]

theorem cubic_outside (cubic : ∀ z,valence G z=3) (c : Actual G) :
    (∑ d∈c.valᶜ,cubicReference G d c)=c.valᶜ.card+(7/10:ℝ)*c.val.card := by
  have scalar (d : Fin m) : cubicReference G d c=1+7/5*charge G d c := by
    unfold cubicReference charge
    rw [ends_sum]
    simp [allowance,cubic]
    ring
  simp only [scalar,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum,
    charge_off_cycle G (fun z => (cubic z).ge)]
  ring

theorem cubic_reference_of_arms (hm : 2≤m) (cubic : ∀ z,valence G z=3)
    (noLoop : ∀ e,(G e).1≠(G e).2) (arms : OppositeArms G)
    (girth : ∀ c : Actual G,13≤c.val.card) : CharacterReferenceBudget G := by
  intro v pos unit odd
  let u d := extend G d (v d)
  let w := deletionMean G u
  have hh := unit_means G hm v pos unit
  have wp (c) : 0≤w c := hh.2.2.1 c
  have count := count_loads G w hh.2.2.2
  have cap : 13*(∑ c,w c)≤m := by
    rw [←count,mul_sum]
    exact sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (by exact_mod_cast girth c) (wp c))
  have size := valence_sum G
  simp only [cubic,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at size
  have trim (c : Actual G) : (∑ d∈c.valᶜ,u d c*Real.log (cubicReference G d c))=∑ d,u d c*Real.log (cubicReference G d c) := by
    apply sum_subset (subset_univ _)
    intro d _ h
    rw [show u d c=0 from hh.2.1 d c (by simpa using h),zero_mul]
  have geom (c : Actual G) : ((m:ℝ)-1-(∑ d∈c.valᶜ,cubicReference G d c))*w c=
      (3/10)*(c.val.card*w c)-w c := by
    rw [cubic_outside G cubic]
    have card : (c.valᶜ.card:ℝ)+c.val.card=m := by exact_mod_cast (show c.valᶜ.card+c.val.card=m by simp)
    rw [←card];ring
  refine ⟨cubicReference G,fun d c _ => ?_,?_⟩
  · rcases visits_binary G c (G d).1 with h|h <;> rcases visits_binary G c (G d).2 with k|k <;>
      norm_num [cubicReference,h,k]
  · have sums := sum_le_sum (s:=univ) (fun d _ => cubic_child_log_at G v unit odd arms noLoop d (cubic _) (cubic _))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sums
    change (m:ℝ)*_≤∑ d,∑ c,u d c*_ at sums
    have lower : (4000/1557:ℝ)*Real.log 2*n≤referenceGain G u (cubicReference G) := by
      unfold referenceGain
      change _≤∑ c,((_)+(_-_)*w c)
      simp only [sum_add_distrib,trim,geom,sum_sub_distrib,←mul_sum,count]
      rw [sum_comm (f:=fun c d => u d c*Real.log (cubicReference G d c))]
      have mEq : (m:ℝ)=(3/2)*n := by linarith only [size]
      rw [mEq] at cap sums ⊢
      linarith only [sums,cap,mul_le_mul_of_nonneg_right cubic_log_numbers.2 (Nat.cast_nonneg (α:=ℝ) n)]
    have pay := mul_le_mul_of_nonneg_left lower entropySlope_pos.le
    have fac : entropySlope*((4000/1557:ℝ)*Real.log 2)=3398/1557 := by
      unfold entropySlope kappa
      field_simp [show Real.log 2≠0 from (Real.log_pos (by norm_num)).ne'];norm_num
    rw [←mul_assoc,fac] at pay
    linarith only [pay,entropySlope_pos]

end
end DistinctCycleLengths.V2.TwoState.Hull.LongRim
