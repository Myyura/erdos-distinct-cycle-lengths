module

public import DistinctCycleLengths.PackingCosts
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Asymptotically lossless rounding for the bounded-rank packing in
Lemma 2.1. Its threshold depends only on the displayed numerical bounds
and the requested error, independently of the finite outcome space. -/
public section
namespace DistinctCycleLengths.PackingLabels
open Finset Filter HadwigerLean HypergraphMatching
open scoped Classical
universe u v t

private theorem eventually_scaled (b c : ℝ) (hc : 0<c) :
    ∀ᶠ q : ℕ in atTop, b ≤ c*(q:ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈b/c⌉₊] with q hq
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hq))

set_option maxHeartbeats 900000 in
/-- If the total mass and number of slots are O(Q), each outcome costs
O(Q) and the pair loads are O(1/Q), select disjoint outcomes. Each type
loses at most εQ in count and the total cost increases by at most εQ². -/
theorem select_asymptotically (r U A C β : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ {I : Type u} {E : Type v} {V : Type t}
      [Fintype I] [Fintype E] [Fintype V] [DecidableEq I] [DecidableEq E] [DecidableEq V]
      (kind : E → I) (cost w : E → ℝ) (slots : E → Finset V),
      (∀ e, 0≤w e) → (∀ e, 0≤cost e ∧ cost e ≤ (C:ℝ)*Q) →
      (∀ e, (slots e).Nonempty ∧ (slots e).card+1 ≤ r) →
      (∑ e,w e) ≤ (U:ℝ)*Q → Fintype.card V ≤ A*Q →
      (∀ v, load w (fun e => v ∈ slots e) ≤ 1) →
      (∀ u v : V, u≠v → load w (fun e => u ∈ slots e ∧ v ∈ slots e) ≤ (β:ℝ)/Q) →
      ∃ S : Finset E, Set.Pairwise (S : Set E) (fun e f => Disjoint (slots e) (slots f)) ∧
        (∀ i, let W := load w (fun e => kind e=i)
          W-ε*Q ≤ ((S.filter (fun e => kind e=i)).card:ℝ) ∧
            ((S.filter (fun e => kind e=i)).card:ℝ) ≤ W) ∧
        (∑ e ∈ S,cost e) ≤ (∑ e,w e*cost e) + ε*(Q:ℝ)^2 := by
  let δ := min (1/2 : ℝ) (ε/((U:ℝ)+3))
  have dpos : 0<δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have dsmall : δ≤1/2 := min_le_left ..
  have dgoal : δ*((U:ℝ)+3) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let k := ⌈(C:ℝ)/δ⌉₊
  have kw : (C:ℝ) ≤ k*δ := (div_le_iff₀ dpos).mp (Nat.le_ceil _)
  let c := δ/((k:ℝ)+1)
  have cp : 0<c := div_pos dpos (by positivity)
  have ck : c*((k:ℝ)+1) = δ := div_mul_cancel₀ _ (by positivity)
  let l := 2*(U+1)
  let H := A + U + r*l + 1
  have Hpos : 0<(H:ℝ) := by dsimp [H]; positivity
  let ξ := δ/(H:ℝ)
  have xp : 0<ξ := div_pos dpos Hpos
  have xh : ξ * H = δ := div_mul_cancel₀ _ Hpos.ne'
  have oneH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by dsimp [H]; omega)
  have x1 : ξ≤1 := (div_le_iff₀ Hpos).mpr (by linarith only [oneH,dsmall])
  let μ := Theorem2.matchingMu r ξ
  have mup : 0<μ := by
    unfold μ Theorem2.matchingMu
    have : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
    positivity
  let η := min δ (μ/2)
  have hp : 0<η := lt_min dpos (by linarith)
  have hd : η≤δ := min_le_left ..
  have hμ : 0<μ-η := by have := min_le_right δ (μ/2); dsimp [η]; linarith
  filter_upwards [eventually_ge_atTop 1, eventually_scaled ((k:ℝ)+1) δ dpos,
      eventually_scaled (β:ℝ) (μ-η) hμ, eventually_scaled 1 ((μ-η)*c) (mul_pos hμ cp),
      eventually_scaled 1 (μ-η) hμ] with Q hQ kb bp mx pp
  intro I E V _ _ _ _ _ _ kind cost w slots hw hcost hs total dim unit pair
  have qpos : 0<(Q:ℝ) := by exact_mod_cast (by omega : 0<Q)
  have αp : 0≤1-δ := by linarith
  have slack : 1-δ ≤ 1-η := by linarith
  have Lpos : 0<l*Q := by dsimp [l]; positivity
  have Lq : (Q:ℝ) ≤ (l*Q:ℕ) := by exact_mod_cast (show Q≤l*Q by dsimp [l]; nlinarith)
  have Lreal : (0:ℝ)<(l*Q:ℕ) := by exact_mod_cast Lpos
  have widthp := mul_pos dpos qpos
  have bound (e) : cost e ≤ (k:ℝ)*(δ*Q) := by
    rw [← mul_assoc]; exact (hcost e).2.trans (mul_le_mul_of_nonneg_right kw qpos.le)
  have pairB (u v : V) (h : u≠v) :
      (1-δ)*load w (fun e => u ∈ slots e ∧ v ∈ slots e) ≤ μ-η := by
    have z := sum_nonneg (s := univ.filter (fun e => u ∈ slots e ∧ v ∈ slots e)) (fun e _ => hw e)
    apply (mul_le_of_le_one_left z (by linarith : 1-δ ≤ 1)).trans
    exact (pair u v h).trans ((div_le_iff₀ qpos).mpr bp)
  have mixed : 1/(c*Q) ≤ μ-η := (div_le_iff₀ (mul_pos cp qpos)).mpr (by rw [← mul_assoc]; exact mx)
  have poolB : (1:ℝ)/(l*Q:ℕ) ≤ μ-η :=
    (one_div_le_one_div_of_le qpos Lq).trans ((div_le_iff₀ qpos).mpr pp)
  have pool : ((1-δ)*(∑ e,w e))/(l*Q:ℕ) ≤ 1-η := by
    apply (div_le_iff₀ Lreal).mpr
    have hi : (U:ℝ) ≤ l := by dsimp [l]; push_cast; linarith
    have massLE : (∑ e,w e) ≤ (l*Q:ℕ) := by
      rw [Nat.cast_mul]; exact total.trans (mul_le_mul_of_nonneg_right hi qpos.le)
    exact (mul_le_mul_of_nonneg_left massLE αp).trans (mul_le_mul_of_nonneg_right slack Lreal.le)
  obtain ⟨S,matchS,hcnt,hfee⟩ := select_cost_bins kind cost w hw slots (fun e => (hs e).1)
    r hr (fun e => (hs e).2) k widthp (fun e => (hcost e).1) bound xp x1 hp αp slack
    (mul_pos cp qpos) unit pairB mixed (l*Q) Lpos pool poolB
  have allpos : 0≤∑ e,w e := sum_nonneg (fun e _ => hw e)
  have Wle : (1-δ)*(∑ e,w e) ≤ (U:ℝ)*Q := (mul_le_of_le_one_left allpos (by linarith)).trans total
  have unused : ξ*((Fintype.card V:ℝ)+(1-δ)*(∑ e,w e)+r*(l*Q:ℕ)) ≤ δ*Q := by
    have nV : (Fintype.card V:ℝ) ≤ A*(Q:ℝ) := by exact_mod_cast dim
    have eq : ξ*((H:ℝ)*Q) = δ*Q := by rw [← mul_assoc,xh]
    apply le_trans _ eq.le
    apply mul_le_mul_of_nonneg_left _ xp.le
    dsimp only [H]; push_cast
    nlinarith only [nV,Wle,qpos.le]
  have quotaLoss : ((k+1:ℕ):ℝ)*(c*Q+1) ≤ 2*δ*Q := by
    push_cast; nlinarith [congrArg (· * (Q:ℝ)) ck]
  refine ⟨S,matchS,?_,?_⟩
  · intro i
    let Wi := load w (fun e => kind e=i)
    have lo : 0≤Wi := sum_nonneg (fun e _ => hw e)
    have Wle' : Wi ≤ (U:ℝ)*Q := (sum_le_univ_sum_of_nonneg hw).trans total
    have cnt := hcnt i
    change ((S.filter (fun e => kind e=i)).card:ℝ) ≤ (1-δ)*Wi ∧ _ at cnt
    refine ⟨?_,cnt.1.trans (mul_le_of_le_one_left lo (by linarith))⟩
    change Wi-ε*Q ≤ _
    have cntLow := cnt.2
    change (1-δ)*Wi - _ - _ ≤ _ at cntLow
    nlinarith only [cntLow,quotaLoss,unused,mul_le_mul_of_nonneg_left Wle' dpos.le,
      mul_le_mul_of_nonneg_right dgoal qpos.le]
  · have nonneg : 0 ≤ (∑ e,w e*cost e) + (δ*Q)*(∑ e,w e) :=
      add_nonneg (sum_nonneg (fun e _ => mul_nonneg (hw e) (hcost e).1)) (mul_nonneg widthp.le allpos)
    apply hfee.trans ((mul_le_of_le_one_left nonneg (by linarith)).trans _)
    have goal : δ*(U:ℝ) ≤ ε := by nlinarith only [dgoal,dpos]
    nlinarith only [mul_le_mul_of_nonneg_left total widthp.le,
      mul_le_mul_of_nonneg_right goal (sq_nonneg (Q:ℝ))]

end DistinctCycleLengths.PackingLabels
