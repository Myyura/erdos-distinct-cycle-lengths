module

public import DistinctCycleLengths.CutoffHistory

/-! Expected deletion cost and the survival bound on active cycles. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} (G : Edges m n) (k : ℕ) (w : Fin m → ℝ)

def activeSet (P : Finset (Piece G)) := P.filter (active G k)
def activeCost (P : Finset (Piece G)) := ∑ p ∈ activeSet G k P, pieceCost G w p
def activeCycles (P : Finset (Piece G)) := ∑ p ∈ activeSet G k P, (pieceCycles G p).card
def bill (P : Finset (Piece G)) := ∑ p ∈ P, profit G w p

theorem active_estimate (P : Finset (Piece G)) (good : ∀ p ∈ P, 0 ≤ profit G w p) :
    (k:ℝ)*activeCost G k w P ≤ 3*activeCycles G k P ∧
    (k:ℝ)*(∑ p ∈ activeSet G k P, 2*(pieceRank G p:ℝ)) ≤ 3*activeCycles G k P := by
  have bound (p) (hp : p ∈ activeSet G k P) : (k:ℝ)*(2*(pieceRank G p:ℝ)) ≤ 3*(pieceCycles G p).card := by
    have r := active_rank_bound G p (mem_filter.mp hp).2
    apply (show _ = ((2*k*pieceRank G p:ℕ):ℝ) by push_cast; ring).le.trans
    exact_mod_cast r
  unfold activeCost activeCycles
  simp only [mul_sum,Nat.cast_sum]
  exact ⟨sum_le_sum (fun p hp => (mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (good p (mem_filter.mp hp).1)) (Nat.cast_nonneg _)).trans (bound p hp)),
    sum_le_sum bound⟩

private theorem survive_pos {dt : ℝ} (hp : 0 ≤ dt) (wpos : ∀ e, 0 ≤ w e) (e : Fin m) :
    0 ≤ survival dt w e ∧ survival dt w e ≤ 1 := by
  constructor
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_one_iff.mpr; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (wpos e)

theorem expected_active_cycles (P : Finset (Piece G)) (sep : Separate G P) (good : ∀ p ∈ P, 0 ≤ profit G w p)
    (wpos : ∀ e, 0 ≤ w e) {dt : ℝ} (hp : 0 ≤ dt) (t : ℕ) :
    expected (survival dt w) (fun h => (activeCycles G k (state G k w P t h):ℝ)) ≤
      ∑ C ∈ cycles G, Real.exp (-(t:ℝ)*dt*∑ e ∈ C,w e) := by
  let survived (h : History m t) (C : Finset (Fin m)) := ∀ e ∈ C, ∀ i, h i e=true
  have pathwise (h : History m t) : (activeCycles G k (state G k w P t h):ℝ) ≤
      ∑ C ∈ cycles G, if survived h C then 1 else 0 := by
    let Q := state G k w P t h
    let A := activeSet G k Q
    obtain ⟨separate,_,alive⟩ := state_valid G k w P wpos sep good t h
    have dis {p q} (ph : p ∈ A) (qh : q ∈ A) (ne : p ≠ q) : Disjoint (pieceCycles G p) (pieceCycles G q) := by
      apply disjoint_left.mpr
      intro C hc hc'
      obtain ⟨cycle,inc⟩ := mem_filter.mp hc
      obtain ⟨e,he⟩ := ((mem_cycles_iff G C).mp cycle).1.1
      exact disjoint_left.mp (separate p (mem_filter.mp ph).1 q (mem_filter.mp qh).1 ne)
        (inc he) ((mem_filter.mp hc').2 he)
    have inc : A.biUnion (pieceCycles G) ⊆ (cycles G).filter (survived h) := by
      intro C hc
      obtain ⟨p,hp,hC⟩ := mem_biUnion.mp hc
      obtain ⟨orig,sub⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨orig,fun e he => alive p (mem_filter.mp hp).1 (mem_filter.mp hp).2 e (sub he)⟩
    have count := card_le_card inc
    rw [card_biUnion (fun p hp q hq ne => dis hp hq ne)] at count
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast count
  apply (expected_mono (fun e => (survive_pos w hp wpos e).1) (fun e => (survive_pos w hp wpos e).2) pathwise).trans
  apply le_of_eq
  unfold expected
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  rw [← mul_sum]
  exact expected_survival w dt C t

theorem one_step_drops (P : Finset (Piece G)) (dt : ℝ) :
    (∑ x : Fin m → Bool, clockMass (survival dt w) x * ∑ p ∈ P, (failed G k p x:ℝ)) ≤
      dt * activeCost G k w P := by
  have one (p : Piece G) : (∑ x : Fin m → Bool, clockMass (survival dt w) x *
      (failed G k p x:ℝ)) ≤ if active G k p then dt*pieceCost G w p else 0 := by
    by_cases act : active G k p
    · have form (x : Fin m → Bool) : (failed G k p x : ℝ) =
          ∑ e ∈ edges G p, if x e=false then 1 else 0 := by simp [failed,act]
      simp_rw [form,mul_sum,mul_ite,mul_one,mul_zero]
      rw [sum_comm]
      simp only [act,ite_true,pieceCost,mul_sum,clock_drop]
      exact sum_le_sum fun e _ => step_failure_le w e
    · simp [failed,act]
  simp_rw [mul_sum]
  rw [sum_comm,activeCost,activeSet,mul_sum,sum_filter]
  exact sum_le_sum fun p _ => one p

/-- Loss in expected profit during one round is at most twice its starting
active cost times the time step. -/
theorem expected_bill_step (P : Finset (Piece G)) (sep : Separate G P) (good : ∀ p ∈ P, 0 ≤ profit G w p)
    (wpos : ∀ e, 0 ≤ w e) {dt : ℝ} (hp : 0 ≤ dt) (t : ℕ) :
    expected (survival dt w) (fun h => bill G w (state G k w P t h)) -
      (2*dt)*expected (survival dt w) (fun h => activeCost G k w (state G k w P t h)) ≤
      expected (survival dt w) (fun h => bill G w (state G k w P (t+1) h)) := by
  let p := survival dt w
  have nonneg (x) : 0 ≤ clockMass p x :=
    clock_nonneg (fun e => (survive_pos w hp wpos e).1) (fun e => (survive_pos w hp wpos e).2) _
  rw [← expected_linear,expected_step]
  apply expected_mono (fun e => (survive_pos w hp wpos e).1) (fun e => (survive_pos w hp wpos e).2)
  intro h
  let Q := state G k w P t h
  obtain ⟨separate,hgood,_⟩ := state_valid G k w P wpos sep good t h
  have one (x : Fin m → Bool) := mul_le_mul_of_nonneg_left (step_spec G k w wpos separate hgood x).2.2 (nonneg x)
  have aggregate := sum_le_sum (s := univ) (fun x _ => one x)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mul_left_comm (clockMass p _) 2,← mul_sum,clock_total,one_mul] at aggregate
  have cost := one_step_drops G k w Q dt
  change bill G w Q - 2*dt*activeCost G k w Q ≤ ∑ x, clockMass p x * bill G w (step G k w Q x)
  change bill G w Q - 2*(∑ x, clockMass p x * ∑ a ∈ Q,(failed G k a x:ℝ)) ≤ _ at aggregate
  change bill G w Q - 2*(∑ x, clockMass p x * ∑ a ∈ Q,(failed G k a x:ℝ)) ≤
    ∑ x, clockMass p x * bill G w (step G k w Q x) at aggregate
  change (∑ x, clockMass p x * ∑ a ∈ Q,(failed G k a x:ℝ)) ≤ dt*activeCost G k w Q at cost
  linarith

end
end DistinctCycleLengths.Mesh.Cutoff
