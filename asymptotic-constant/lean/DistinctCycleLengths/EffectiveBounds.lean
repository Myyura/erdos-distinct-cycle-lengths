module
public import DistinctCycleLengths.MeshLimit
public import DistinctCycleLengths.MeshGridSolver

/-! Passing uniform seed estimates to the sharp supremum and a finite rational
search with an explicit mesh index for a chosen precision. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter Finset Mesh
open scoped Classical

def SeedMeshEstimate : Prop := ∀ {n k : ℕ} {H : SimpleGraph (Fin n)}, H.Connected →
  DistinctLengths H → 0 < rank H → 0 < edgeCount H → 4 ≤ k →
  let γ := (rank H : ℝ)^2/edgeCount H
  γ-(2*γ+8*Real.log k+6)/k ≤ meshValue k

theorem explicit_upper_of_seed_bounds (h : SeedMeshEstimate) {k : ℕ} (hk : 4≤k) :
    Paper.meshGap k ≤ (14+8*Real.log k)/k := by
  unfold Paper.meshGap
  by_contra! bad
  obtain ⟨n,H,conn,dist,me,rp,gt,lo⟩ := near_optimal_seed
    (a := meshValue k + (14+8*Real.log k)/k) (by linarith)
  have cp : sharpCoefficient^2 ≤ 4 := by
    nlinarith only [pow_le_pow_left₀ coefficient_bounds.1 coefficient_bounds.2 2]
  let γ := (rank H:ℝ)^2/edgeCount H
  change γ ≤ _ at lo
  have bound : γ-(2*γ+8*Real.log k+6)/k ≤ meshValue k := h conn dist rp me hk
  have loss : (2*γ+8*Real.log k+6)/k ≤ (14+8*Real.log k)/k :=
    div_le_div_of_nonneg_right (by linarith only [lo,cp]) (Nat.cast_nonneg _)
  change _ < γ at gt
  linarith only [gt,loss,bound]

theorem effective_of_bounds
    (explicit : ∀ {k : ℕ}, 4≤k → Paper.meshGap k ≤ (14+8*Real.log k)/k)
    (asymptotic : ∃ B : ℝ, 0<B ∧ ∀ᶠ k : ℕ in atTop, Paper.meshGap k ≤ B/k) :
    Paper.effectiveApproximation := by
  obtain ⟨B,pos,up⟩ := asymptotic
  refine ⟨⟨1/4,B,by norm_num,pos,?_⟩,fun k hk => ⟨meshGap_lower (by omega),explicit hk⟩⟩
  filter_upwards [up,eventually_ge_atTop 1] with k high hk
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr hk
  refine ⟨le_trans ?_ (meshGap_lower hk),high⟩
  have one : (1:ℝ)≤k := by exact_mod_cast hk
  field_simp
  nlinarith

/-- Computing these rational numbers uses only natural-number arithmetic
and the exhaustive finite mesh LP search. -/
def searchMeshIndex (d : ℕ) := (32*d)^2

def searchSquaredCoefficient (p : ℕ) : ℚ :=
  gridValue (searchMeshIndex (p+1)) p

set_option maxHeartbeats 600000 in
theorem squared_search_spec
    (explicit : ∀ {k : ℕ}, 4≤k → Paper.meshGap k ≤ (14+8*Real.log k)/k) (p : ℕ) :
    0 ≤ (searchSquaredCoefficient p : ℝ) ∧
    (searchSquaredCoefficient p : ℝ) ≤ sharpCoefficient^2 ∧
    sharpCoefficient^2 - searchSquaredCoefficient p ≤ 2/(p+1:ℝ) := by
  let d := p+1
  let k := searchMeshIndex d
  have dp : 0 < d := Nat.zero_lt_succ _
  have kt : 4≤k := by change 2^2 ≤ (32*d)^2; exact Nat.pow_le_pow_left (by omega) 2
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have kd : (k:ℝ) = (32*(d:ℝ))^2 := by simp [k,searchMeshIndex]
  have sk : Real.sqrt k = 32*(d:ℝ) := by rw [kd,Real.sqrt_sq (by positivity)]
  have hlog : Real.log k ≤ 2*Real.sqrt k := by
    have h := Real.log_le_rpow_div kp.le (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith only [h]
  have bound : (14+8*Real.log k)/(k:ℝ) ≤ 1/(d:ℝ) := by
    rw [div_le_div_iff₀ kp (Nat.cast_pos.mpr dp),one_mul]
    rw [sk] at hlog
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast dp
    nlinarith only [kd,mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg d: (0:ℝ)≤d),
      mul_nonneg (sub_nonneg.mpr d1) (Nat.cast_nonneg (α:=ℝ) d)]
  obtain ⟨low,up⟩ := gridValue_spec k p
  have mesh := meshValue_le_sharp (k:=k) (by omega)
  have gap := explicit kt
  unfold Paper.meshGap at gap
  change 0 ≤ (gridValue k p:ℝ) ∧ _
  refine ⟨?_,low.trans mesh,?_⟩
  · exact_mod_cast gridValue_nonneg k p
  · have dd : (d:ℝ) = (p:ℝ)+1 := by simp [d]
    rw [dd] at bound
    change sharpCoefficient^2-(gridValue k p:ℝ) ≤ _
    rw [show (2:ℝ)/((p:ℝ)+1) = 1/(p+1:ℝ) + 1/(p+1:ℝ) by ring]
    linarith only [up,gap,bound]

end DistinctCycleLengths
