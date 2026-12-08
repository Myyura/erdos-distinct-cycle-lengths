module
public import DistinctCycleLengths.V2KernelPayment
public import DistinctCycleLengths.V2SimplePayment

/-! Equal weights on real triangles give an entropy source whenever each
edge lies in a common number d of at least 64 retained triangles. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Real RigidApex Mesh Mesh.EarCount Mesh.Subdivision
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem small_weight_pays {w : ℝ} (pw : 0<w) (small : w≤1/64) :
    6*w≤kernelHeight w := by
  have log2 := log_pos (by norm_num : 1<(2:ℝ))
  have lw := log_le_log pw small
  have binary : log (1/(64:ℝ)) = -6*log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,one_div,log_inv,log_pow]
    norm_num
  rw [binary] at lw
  have logquot : log w/log 2 ≤ -6 := (div_le_iff₀ log2).mpr lw
  have factor : 6 ≤ alpha*((8/3-kappa)-kappa*(log w/log 2)) := by
    norm_num [alpha,beta,kappa] at ⊢
    linarith only [logquot]
  convert mul_le_mul_of_nonneg_right factor pw.le using 1
  unfold kernelHeight
  ring

theorem uniform_triangles {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (g : E → V × V)
    (T : I → Finset E) (cycle : ∀ i,Circuit g (T i)) (unique : Function.Injective T)
    (size : ∀ i,(T i).card=3) (nv : 1≤Fintype.card V)
    (d : ℕ) (large : 64≤d) (regular : ∀ e : E,(univ.filter (fun i => e∈T i)).card=d) :
    Coverage g stateMass kernelPaying := by
  let w : ℝ := 1/(d:ℝ)
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega)
  have wp : 0<w := by dsimp [w]; positivity
  have tiny : w≤1/64 := by apply one_div_le_one_div_of_le (by norm_num);exact_mod_cast large
  let D : Payment g := ⟨I,inferInstance,T,cycle,unique,fun _ _ => ⟨w,kernelHeight w⟩⟩
  have load : D.UnitLoads := by
    intro s e
    unfold Payment.load
    have weight : (∑ i,if e∈T i then w else 0) = 1 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,regular]
      exact mul_one_div_cancel dp.ne'
    convert! weight using 1
    apply sum_congr rfl; intro i _; by_cases h:e∈T i <;> simp [D,h]
  refine ⟨D,load,?_,?_⟩
  · intro i
    apply Mixture.pure
    right
    rw [show statesOf (D.label i) = (fun _ => ⟨w,kernelHeight w⟩) from funext (fun s => by cases s <;> rfl)]
    exact kernel_generated wp
  · have inc (e : E) : (∑ i, if e∈T i then w else 0)=1 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,regular]
      exact mul_one_div_cancel dp.ne'
    have count := sum_congr (s₁:=univ) rfl (fun e _ => inc e)
    rw [sum_comm] at count
    simp only [←sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,size,card_univ] at count
    change 2*((Fintype.card E:ℝ)-Fintype.card V+1) ≤ ∑ s,stateMass s*(∑ _i : I,kernelHeight w)
    rw [←sum_mul,stateMass_sum,one_mul,sum_const,nsmul_eq_mul]
    have height := mul_le_mul_of_nonneg_left (small_weight_pays wp tiny) (Nat.cast_nonneg (Fintype.card I) : (0:ℝ)≤_)
    have vn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast nv
    push_cast at count
    rw [card_univ]
    nlinarith only [height,count,vn]

end
end DistinctCycleLengths.V2.TwoState.Hull
