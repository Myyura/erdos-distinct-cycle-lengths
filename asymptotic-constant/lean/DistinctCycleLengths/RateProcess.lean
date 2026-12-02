module
public import DistinctCycleLengths.RateHistories
public import DistinctCycleLengths.RateRoundExpectation
public import DistinctCycleLengths.RateSelection

/-! The actual multistage process. A history records all activation and
deletion marks. The selected sets are matchings for every history. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset HadwigerLean.FiniteBernoulli
open scoped Classical
noncomputable section

structure Process (E V J : Type*) where
  edge : E → Finset V
  initial : J → E → ℝ
  stage : ℕ → J
  h : ℝ
  η : ℝ
  u : ℝ

abbrev Mark (E V : Type*) := (E ⊕ V) → Bool
variable {E V J : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
namespace Process
variable (P : Process E V J)

def state : List (Mark E V) → J → E → ℝ
  | [], j => P.initial j
  | ω::xs, j => repair P.edge (fun e => candidate P.edge P.h (P.edge e) (state xs j e) ω) P.η P.u

def active (xs : List (Mark E V)) := P.state xs (P.stage xs.length)

def transition (xs : List (Mark E V)) :=
  weight (expMarkProbability (rate P.edge (P.active xs) P.h))

def picked (xs : List (Mark E V)) (ω : Mark E V) :=
  univ.filter fun e => 0 < P.active xs e ∧ ω ∈ isolated P.edge e

def chosen : List (Mark E V) → Finset E
  | [] => ∅
  | ω::xs => P.picked xs ω ∪ chosen xs

structure Valid (D : ℝ) : Prop where
  positiveStep : 0 ≤ P.h
  repairTolerance : 0 ≤ P.η
  pairTolerance : 0 < P.u
  nonempty : ∀ e, (P.edge e).Nonempty
  rank : ∀ e, ((P.edge e).card:ℝ) ≤ D
  initial_nonneg : ∀ j e, 0 ≤ P.initial j e
  capacity : ∀ j v, load P.edge (P.initial j) v ≤ 1
  codegree : ∀ j v x, v ≠ x → pairLoad P.edge (P.initial j) v x ≤ P.u

omit [DecidableEq E] [Fintype V] in
theorem state_bounds {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) (j : J) :
    (∀ e, 0 ≤ P.state xs j e) ∧ (∀ v, load P.edge (P.state xs j) v ≤ 1) ∧
      (∀ v x, v ≠ x → pairLoad P.edge (P.state xs j) v x ≤ P.u) := by
  induction xs with
  | nil => exact ⟨H.initial_nonneg j,H.capacity j,H.codegree j⟩
  | cons ω xs ih =>
    let z (e : E) := candidate P.edge P.h (P.edge e) (P.state xs j e) ω
    have hz (e) : 0 ≤ z e := by unfold z candidate; split_ifs <;> simp [mul_nonneg (Real.exp_nonneg _) (ih.1 e)]
    obtain ⟨he,hs,hp⟩ := repairs_bounded P.edge z hz P.η P.u H.repairTolerance H.pairTolerance.le
    exact ⟨fun e => (he e).1,hs,hp⟩

omit [DecidableEq E] in
theorem transition_positive {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) (ω) : 0 ≤ P.transition xs ω := by
  have b := P.state_bounds H xs (P.stage xs.length)
  exact weight_nonneg _ (probabilities_valid P.edge (P.active xs) P.h H.positiveStep b.1 b.2.1) ω

theorem transition_sum (xs : List (Mark E V)) : ∑ ω, P.transition xs ω = 1 := sum_weight _

omit [DecidableEq E] [Fintype V] in
theorem state_le_candidate {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) (ω : Mark E V) (j : J) (e : E) :
    P.state (ω::xs) j e ≤ candidate P.edge P.h (P.edge e) (P.state xs j e) ω := by
  have b := (P.state_bounds H xs j).1
  let z (f : E) := candidate P.edge P.h (P.edge f) (P.state xs j f) ω
  have hz (f) : 0 ≤ z f := by unfold z candidate; split_ifs <;> simp [mul_nonneg (Real.exp_nonneg _) (b f)]
  exact ((repairs_bounded P.edge z hz P.η P.u H.repairTolerance H.pairTolerance.le).1 e).2

omit [DecidableEq E] [Fintype V] in
theorem previous_state {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) (ω : Mark E V)
    {j : J} {e : E} (he : 0 < P.state (ω::xs) j e) :
    0 < P.state xs j e ∧ ω ∈ survived P.edge (P.edge e) := by
  have cand := he.trans_le (P.state_le_candidate H xs ω j e)
  unfold candidate at cand; split_ifs at cand with hit
  · exact ⟨(mul_pos_iff_of_pos_left (Real.exp_pos _)).mp cand,hit⟩
  · exact False.elim (lt_irrefl _ cand)

omit [Fintype V] in
theorem chosen_compatible {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) :
    (∀ j e, 0 < P.state xs j e → ∀ f ∈ P.chosen xs, Disjoint (P.edge e) (P.edge f)) := by
  induction xs with
  | nil => simp [chosen]
  | cons ω xs ih =>
    intro j e he f hf
    obtain ⟨prev,surv⟩ := P.previous_state H xs ω he
    rcases mem_union.mp hf with now | before
    · exact survive_disjoint P.edge ω (mem_filter.mp now).2.2 surv
    · exact ih j e prev f before

omit [Fintype V] in
theorem picked_disjoint {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) (ω : Mark E V) :
    Disjoint (P.picked xs ω) (P.chosen xs) := by
  apply disjoint_left.mpr; intro e he hf
  have z := P.chosen_compatible H xs (P.stage xs.length) e (mem_filter.mp he).2.1 e hf
  exact (not_disjoint_iff.mpr ⟨(H.nonempty e).choose,(H.nonempty e).choose_spec,(H.nonempty e).choose_spec⟩) z

omit [Fintype V] in
theorem chosen_matching {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) :
    (P.chosen xs : Set E).Pairwise (fun e f => Disjoint (P.edge e) (P.edge f)) := by
  induction xs with
  | nil => simp [chosen]
  | cons ω xs ih =>
    intro e he f hf hne
    rcases mem_union.mp he with a|a <;> rcases mem_union.mp hf with b|b
    · exact isolated_disjoint P.edge ω hne (mem_filter.mp a).2.2 (mem_filter.mp b).2.2
    · exact P.chosen_compatible H xs _ e (mem_filter.mp a).2.1 f b
    · exact (P.chosen_compatible H xs _ f (mem_filter.mp b).2.1 e a).symm
    · exact ih a b hne

theorem picked_score {D : ℝ} (H : P.Valid D) (xs : List (Mark E V)) (score : E → ℝ)
    (hs : ∀ e, 0 ≤ score e) :
    P.h*Real.exp (-P.h*D)*(∑ e, P.active xs e*score e) ≤
      average P.edge (P.active xs) P.h (fun ω => ∑ e ∈ P.picked xs ω, score e) := by
  have b := P.state_bounds H xs (P.stage xs.length)
  let c := P.h*Real.exp (-P.h*D)
  have z (e : E) : c*(P.active xs e*score e) ≤
      average P.edge (P.active xs) P.h (fun ω =>
        if 0 < P.active xs e ∧ ω ∈ isolated P.edge e then score e else 0) := by
    by_cases pos : 0 < P.active xs e
    · have pp := isolated_probability_ge P.edge (P.active xs) P.h D H.positiveStep b.1 b.2.1
          e (H.nonempty e) (H.rank e)
      have eq : average P.edge (P.active xs) P.h (fun ω =>
          if 0 < P.active xs e ∧ ω ∈ isolated P.edge e then score e else 0) =
        probRound P.edge (P.active xs) P.h (isolated P.edge e)*score e := by
        unfold average HadwigerLean.FiniteBernoulli.expect probRound prob
        rw [sum_mul]; apply sum_congr rfl; intro ω _
        by_cases hit : ω ∈ isolated P.edge e <;> simp [pos,hit]
      rw [eq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right pp (hs e)
    · have eq := le_antisymm (le_of_not_gt pos) (b.1 e)
      have eq' : P.active xs e = 0 := eq
      simp [eq',average,HadwigerLean.FiniteBernoulli.expect]
  change c*_ ≤ _
  rw [mul_sum]
  apply (sum_le_sum (s := univ) (fun e _ => z e)).trans
  apply le_of_eq
  simp_rw [average_eq]
  rw [← conditional_sum]
  congr 1; funext ω; simp [picked,sum_filter]

end Process
end
end DistinctCycleLengths.RateRound
