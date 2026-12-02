module
public import DistinctCycleLengths.RateProcess

/-! The joint moment through all previous rounds, and a recurrence for the
expected repaired weight of one marked edge in any unexpired list. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound.Process
open Finset
open scoped Classical
noncomputable section
variable {E V J : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (P : Process E V J)

def pairFactor (D : ℝ) (e f : E) := Real.exp (P.h*(((P.edge e∩P.edge f).card:ℝ)-2+2*D^2*P.u))

def expected (i : ℕ) (j : J) (e : E) := RateHistory.mean P.transition i (fun xs => P.state xs j e)

def stepProduct (xs : List (Mark E V)) (j : J) (e f : E) :=
  average P.edge (P.active xs) P.h (fun ω =>
    candidate P.edge P.h (P.edge e) (P.state xs j e) ω *
    candidate P.edge P.h (P.edge f) (P.state xs j f) ω)

theorem stepProduct_le {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) (j : J) (e f : E) :
    P.stepProduct xs j e f ≤ P.pairFactor D e f*(P.state xs j e*P.state xs j f) := by
  have b := P.state_bounds H xs (P.stage xs.length)
  have t := P.state_bounds H xs j
  exact average_joint_le P.edge (P.active xs) P.h P.u D H.positiveStep b.1 H.pairTolerance.le
    b.2.2 _ _ (H.rank e) (H.rank f) _ _ (t.1 e) (t.1 f)

theorem joint_state {D : ℝ} (H : P.Valid D) (i : ℕ) (j : J) (e f : E) :
    RateHistory.mean P.transition i (fun xs => P.state xs j e * P.state xs j f) ≤
      (P.pairFactor D e f)^i*(P.initial j e*P.initial j f) := by
  induction i with
  | zero => simp [RateHistory.mean,state]
  | succ i ih =>
    let F := P.pairFactor D e f
    have step (xs : List (Mark E V)) : (∑ ω, P.transition xs ω *
        (P.state (ω::xs) j e*P.state (ω::xs) j f)) ≤ F*(P.state xs j e*P.state xs j f) := by
      apply le_trans _ (P.stepProduct_le H xs j e f)
      apply sum_le_sum; intro ω _
      apply mul_le_mul_of_nonneg_left _ (P.transition_positive H xs ω)
      have t := (P.state_bounds H (ω::xs) j).1
      exact mul_le_mul (P.state_le_candidate H xs ω j e) (P.state_le_candidate H xs ω j f)
        (t f) ((t e).trans (P.state_le_candidate H xs ω j e))
    unfold RateHistory.mean
    apply (RateHistory.mono P.transition (P.transition_positive H) i (fun xs _ => step xs)).trans
    rw [RateHistory.scale,pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _).symm

theorem joint_candidate {D : ℝ} (H : P.Valid D) (i : ℕ) (j : J) (e f : E) :
    RateHistory.mean P.transition i (fun xs => P.stepProduct xs j e f) ≤
      (P.pairFactor D e f)^(i+1)*(P.initial j e*P.initial j f) := by
  apply (RateHistory.mono P.transition (P.transition_positive H) i (fun xs _ => P.stepProduct_le H xs j e f)).trans
  rw [RateHistory.scale,pow_succ']
  exact (mul_le_mul_of_nonneg_left (P.joint_state H i j e f) (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _).symm

structure Constants (D δ : ℝ) : Prop where
  rank_nonneg : 0 ≤ D
  eta_pos : 0 < P.η
  delta_le_one : δ ≤ 1
  moments : ∃ t b : ℝ, 0 ≤ t ∧ 0 ≤ b ∧
    Real.exp (P.h*(9*D^2*P.u/2)) ≤ 1+t ∧
    Real.exp (P.h*(2*D+9*D^2*P.u/2)) ≤ b ∧ D*(t+3*b*D*P.u)/P.η^2 ≤ δ

theorem expected_step {D δ : ℝ} (H : P.Valid D) (K : P.Constants D δ) (i : ℕ) (j : J) (e : E) :
    Real.exp (-P.h)*(1-δ)/(1+P.η)*P.expected i j e ≤ P.expected (i+1) j e +
      P.u⁻¹*(∑ f ∈ univ.filter (fun f => overlaps (P.edge e) (P.edge f)),
        P.pairFactor D e f^(i+1)*(P.initial j e*P.initial j f)) := by
  obtain ⟨t,b,ht,hb,hmoderate,hworst,hδ⟩ := K.moments
  let F := Real.exp (-P.h)*(1-δ)/(1+P.η)
  let N := univ.filter (fun f => overlaps (P.edge e) (P.edge f))
  have step (xs : List (Mark E V)) : F*P.state xs j e ≤
      (∑ ω, P.transition xs ω*P.state (ω::xs) j e)+P.u⁻¹*(∑ f ∈ N, P.stepProduct xs j e f) := by
    have current := P.state_bounds H xs (P.stage xs.length)
    have other := P.state_bounds H xs j
    apply average_repair P.edge (P.active xs) (P.state xs j) P.h P.u P.η δ H.positiveStep
      current.1 other.1 H.pairTolerance H.repairTolerance K.delta_le_one current.2.1 e
    apply le_trans _ hδ
    exact single_repair_probability P.edge (P.active xs) (P.state xs j) P.h P.u D t b P.η
      H.positiveStep current.1 other.1 H.pairTolerance.le K.rank_nonneg ht hb K.eta_pos
      current.2.1 other.2.1 current.2.2 other.2.2 H.rank hmoderate hworst (P.edge e) (H.rank e)
  have h := RateHistory.mono P.transition (P.transition_positive H) i (fun xs _ => step xs)
  rw [RateHistory.scale,RateHistory.add,RateHistory.scale,
    RateHistory.sum P.transition i N (fun f xs => P.stepProduct xs j e f)] at h
  apply h.trans; apply add_le_add_right; apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr H.pairTolerance.le)
  apply sum_le_sum; intro f _; exact P.joint_candidate H i j e f

end
end DistinctCycleLengths.RateRound.Process
