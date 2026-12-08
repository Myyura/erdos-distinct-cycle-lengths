module
public import DistinctCycleLengths.V2KernelWheelLoads

/-! A wheel admits a translation-invariant dyadic payment on its rim
and the real cycles obtained by closing rim arcs with two spokes. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Wheel
open Finset Real Mesh Mesh.EarCount Mesh.Subdivision
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def dyadicWeight (p : ℕ) : ℚ := 1/(2:ℚ)^p
def dyadicHeight (p : ℕ) : ℚ :=
  (1557/1699) * ((8/3 - 1699/2000) + (1699/2000)*p) * dyadicWeight p

theorem dyadic_height_exact (p : ℕ) :
    kernelHeight (dyadicWeight p : ℝ) = (dyadicHeight p : ℝ) := by
  have nonzero := (log_pos (by norm_num : 1 < (2:ℝ))).ne'
  have eq : log (dyadicWeight p : ℝ) = -((p:ℝ)*log 2) := by
    simp [dyadicWeight, one_div, log_inv, log_pow]
  unfold kernelHeight
  rw [eq]
  unfold dyadicHeight alpha beta kappa
  push_cast
  field_simp
  ring

variable {n : ℕ} [NeZero n]

/-- The two incidence equations and the entropy score are scalar
conditions on arc lengths, uniformly over all rotations. -/
theorem dyadic_payment {K : ℕ} (lt : K<n) (rimPower : ℕ) (power : Fin K → ℕ)
    (spokes : (∑ i, 2 * dyadicWeight (power i)) = 1)
    (boundary : dyadicWeight rimPower + ∑ i, ((i.val+1:ℕ):ℚ)*dyadicWeight (power i) = 1)
    (score : 2 * (n:ℚ) ≤ dyadicHeight rimPower + n * ∑ i, dyadicHeight (power i)) :
    Coverage (graph n) stateMass kernelPaying := by
  let I := Option (Fin K × ZMod n)
  let pow : I → ℕ := Option.elim' rimPower (fun t => power t.1)
  let D : Payment (graph n) := {
    I := I, finite := inferInstance, edges := edges lt,
    valid := fun
      | none => rim_cycle
      | some (i,a) => arc_cycle (by omega) (lt_of_le_of_lt i.isLt lt) a,
    unique := unique_edges lt,
    label := fun i _ => ⟨dyadicWeight (pow i),kernelHeight (dyadicWeight (pow i))⟩ }
  refine ⟨D,?_,?_,?_⟩
  · intro s e
    have load : (∑ i : Option (Fin K × ZMod n), if e ∈ edges lt i then (dyadicWeight (pow i):ℝ) else 0)=1 := by
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      rcases e with x|x
      · simp only [pow,edges,rim,inl_mem_disjSum,mem_univ,ite_true,Option.elim'_none,
          Option.elim'_some,rim_load]
        exact_mod_cast boundary
      · simp only [pow,edges,rim,inr_mem_disjSum,notMem_empty,ite_false,zero_add,Option.elim'_some]
        simp_rw [spoke_load (Nat.zero_lt_succ _)]
        exact_mod_cast spokes
    unfold Payment.load
    convert! load using 1
    apply sum_congr rfl
    intro i _
    by_cases hit : e ∈ edges lt i <;> simp [D,hit]
  · intro i
    have pos : 0 < (dyadicWeight (pow i):ℝ) := by
      unfold dyadicWeight; push_cast; positivity
    apply Mixture.pure
    right
    rw [show statesOf (D.label i) = (fun _ => ⟨dyadicWeight (pow i),kernelHeight (dyadicWeight (pow i))⟩)
      from funext (fun s => by cases s <;> rfl)]
    exact kernel_generated pos
  · change 2*((Fintype.card (ZMod n ⊕ ZMod n):ℝ)-Fintype.card (Option (ZMod n))+1) ≤
      ∑ s,stateMass s*(∑ i : Option (Fin K × ZMod n), kernelHeight (dyadicWeight (pow i)))
    simp only [←sum_mul,stateMass_sum,one_mul,Fintype.card_sum,Fintype.card_option,
      ZMod.card,Fintype.sum_option,Fintype.sum_prod_type,pow,Option.elim'_none,Option.elim'_some,
      dyadic_height_exact,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
    have val := (Rat.cast_le (K:=ℝ)).mpr score
    push_cast at val ⊢
    linarith only [val]

def geometricPower {K : ℕ} (i : Fin K) : ℕ := min (i.val+2) K

/-- With thirteen or more rim vertices the arc distribution has length
at most twelve; its per-rank intercept already exceeds two. The
twelve-rim wheel also uses the positive height of its rim cycle. -/
theorem covered (large : 12 ≤ n) : Coverage (graph n) stateMass kernelPaying := by
  by_cases low : n=12
  · subst n
    exact dyadic_payment (K:=11) (by decide) 11 geometricPower (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · apply dyadic_payment (K:=12) (by omega) 12 geometricPower
      (by decide +kernel) (by decide +kernel)
    have per : (2:ℚ) ≤ ∑ i : Fin 12, dyadicHeight (geometricPower i) := by decide +kernel
    have reserve : 0 ≤ dyadicHeight 12 := by decide +kernel
    have bound := mul_le_mul_of_nonneg_left per (Nat.cast_nonneg n : 0 ≤ (n:ℚ))
    linarith only [bound,reserve]

end
end DistinctCycleLengths.V2.TwoState.Hull.Wheel
