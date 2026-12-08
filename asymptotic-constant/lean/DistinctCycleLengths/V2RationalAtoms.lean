module
public import DistinctCycleLengths.V2KernelPayment
public import DistinctCycleLengths.V2AreaEndpoints

/-! Rational witnesses for payments that round an entropy intercept down.
An exact generated payment realizes the two slopes and can pay at least
the two rational intercepts, before or after finite mixtures. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Real
noncomputable section

abbrev QPair := Bool → QPoint
def Realizes (q : QPair) (x : Pair) : Prop := Mixture Atom x ∧
  ∀ s, (q s).1 = (x s).weight ∧ ((q s).2:ℝ) ≤ (x s).height
def Usable (q : QPair) := ∃ x, Realizes q x

theorem real_zero : Usable (fun _ => (0,0)) := by
  exact ⟨zeroPair,.pure (Or.inl rfl),fun _ => by norm_num [zeroPair]⟩

theorem real_word (is : List (Fin 5)) : Usable (fun s => rationalWord s is) := by
  refine ⟨word is,.pure (Or.inr (Or.inl ⟨is,rfl⟩)),?_⟩
  intro s; simp [word,word_rat]

def entropyTest (w h : ℚ) (s : ℕ) : Bool :=
  decide (0 < w ∧ 1 ≤ 2^s*w ∧ logUpper w s 26 ≤ 0 ∧ h ≤ (cRat-aLow*logUpper w s 26)*w)

theorem entropy_test_sound {w h : ℚ} {shift : ℕ} (ok : entropyTest w h shift=true) :
    Usable (fun _ => (w,h)) := by
  obtain ⟨hw,hs,hlog,pay⟩ := of_decide_eq_true ok
  have pos : 0 < (w:ℝ) := by exact_mod_cast hw
  let x : Pair := fun _ => ⟨w,kernelHeight w⟩
  refine ⟨x,.pure (Or.inr (kernel_generated pos)),fun _ => ⟨rfl,?_⟩⟩
  have lg := (log_bounds hw hs 26).2
  have up : (logUpper w shift 26:ℝ) ≤ 0 := by exact_mod_cast hlog
  have raised := (mul_le_mul_of_nonneg_left lg temperature_pos.le).trans
    (mul_le_mul_of_nonpos_right a_enclosure.1 up)
  have pay' := (Rat.cast_le (K := ℝ)).mpr pay
  push_cast at pay'
  rw [centre_rat] at pay'
  have beta_eq : alpha*kappa=beta := by norm_num [alpha,kappa,beta]
  have eq : kernelHeight w = (centre-temperature*log w)*w := by
    unfold kernelHeight centre temperature
    rw [←beta_eq]; ring
  change (h:ℝ) ≤ kernelHeight w
  rw [eq]
  exact pay'.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left raised _) pos.le)

def qBlend (u : ℚ) (x y : QPair) : QPair := fun s =>
  (u*(x s).1+(1-u)*(y s).1,u*(x s).2+(1-u)*(y s).2)

theorem usable_blend {u : ℚ} {x y : QPair} (lo : 0 ≤ u) (hi : u ≤ 1)
    (a : Usable x) (b : Usable y) : Usable (qBlend u x y) := by
  obtain ⟨X,hX,eX⟩ := a
  obtain ⟨Y,hY,eY⟩ := b
  have lo' : (0:ℝ) ≤ u := by exact_mod_cast lo
  have hi' : (u:ℝ) ≤ 1 := by exact_mod_cast hi
  refine ⟨blend u X Y,.mix lo' hi' hX hY,fun s => ?_⟩
  simp only [qBlend,blend,mean,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,(eX s).1,(eY s).1]
  exact ⟨trivial,add_le_add (mul_le_mul_of_nonneg_left (eX s).2 lo')
    (mul_le_mul_of_nonneg_left (eY s).2 (sub_nonneg.mpr hi'))⟩

end
end DistinctCycleLengths.V2.TwoState.Hull
