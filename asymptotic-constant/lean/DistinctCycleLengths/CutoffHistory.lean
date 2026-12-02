module

public import DistinctCycleLengths.CutoffTransition
public import DistinctCycleLengths.CutoffClocks

/-! Histories of the finite-step deletion process. Only the currently
active part is exposed to the fresh independent clocks. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset BlockSplit Subdivision
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} (G : Edges m n) (k : ℕ) (w : Fin m → ℝ)
abbrev History (m t : ℕ) := Fin t → Fin m → Bool

def state (P : Finset (Piece G)) : (t : ℕ) → History m t → Finset (Piece G)
  | 0, _ => P
  | t+1, h => step G k w (state P t (Fin.tail h)) (h 0)

theorem state_valid (P : Finset (Piece G)) (wpos : ∀ e, 0 ≤ w e)
    (sep : Separate G P) (good : ∀ p ∈ P, 0 ≤ profit G w p) (t : ℕ) (h : History m t) :
    Separate G (state G k w P t h) ∧ (∀ p ∈ state G k w P t h, 0 ≤ profit G w p) ∧
      (∀ p ∈ state G k w P t h, active G k p → ∀ e ∈ edges G p, ∀ s, h s e=true) := by
  induction t with
  | zero => exact ⟨sep,good,fun _ _ _ _ _ s => s.elim0⟩
  | succ t ih =>
    let Q := state G k w P t (Fin.tail h)
    obtain ⟨qs,qg,history⟩ := ih (Fin.tail h)
    have spec := step_spec G k w wpos qs qg (h 0)
    refine ⟨spec.1,spec.2.1,?_⟩
    intro q hq act e he s
    obtain ⟨p,hp,child⟩ := mem_biUnion.mp hq
    have hs := (child_spec G k w wpos p (qg p hp) _).2.1 q child
    exact Fin.cases ((hs.2.2 act).2 e he) (fun s => history p hp (hs.2.2 act).1 e (hs.1 he) s) s

def historyMass (p : Fin m → ℝ) {t : ℕ} (h : History m t) := ∏ s, clockMass p (h s)
def expected (p : Fin m → ℝ) {t : ℕ} (f : History m t → ℝ) := ∑ h, historyMass p h * f h

theorem expected_step (p : Fin m → ℝ) (f : History m (t+1) → ℝ) :
    expected p f = expected p (fun h : History m t => ∑ x, clockMass p x * f (Fin.cons x h)) := by
  unfold expected
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Fin m → Bool)).sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change historyMass p (Fin.cons x h) * f (Fin.cons x h) = _
  simp only [historyMass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem expected_const (p : Fin m → ℝ) (t : ℕ) (a : ℝ) :
    expected p (fun _ : History m t => a) = a := by
  induction t with
  | zero => simp [expected,historyMass]
  | succ t ih =>
    rw [expected_step]
    simpa only [← sum_mul,clock_total,one_mul] using ih

theorem expected_linear (p : Fin m → ℝ) (a : ℝ) (f g : History m t → ℝ) :
    expected p (fun h => f h - a*g h) = expected p f - a*expected p g := by
  simp [expected,mul_sub,mul_sum,sum_sub_distrib,mul_left_comm]

theorem expected_mono {p : Fin m → ℝ} (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1)
    {f g : History m t → ℝ} (cmp : ∀ h, f h ≤ g h) : expected p f ≤ expected p g :=
  sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (cmp h) (prod_nonneg fun s _ => clock_nonneg h₀ h₁ (h s))

/-- Joint probability that a prescribed edge set has survived every
step, irrespective of whether the algorithm kept these edges active. -/
theorem expected_survival (dt : ℝ) (S : Finset (Fin m)) (t : ℕ) :
    expected (survival dt w) (fun h : History m t => if ∀ e ∈ S, ∀ s, h s e=true then 1 else 0) =
      Real.exp (-(t:ℝ)*dt*(∑ e ∈ S,w e)) := by
  induction t with
  | zero => simp [expected_const]
  | succ t ih =>
    rw [expected_step]
    have split (h : History m t) : (∑ x, clockMass (survival dt w) x *
        (if ∀ e ∈ S, ∀ i, (Fin.cons x h : History m (t+1)) i e=true then 1 else 0)) =
        Real.exp (-dt*(∑ e ∈ S,w e)) * (if ∀ e ∈ S, ∀ s, h s e=true then 1 else 0) := by
      by_cases past : ∀ e ∈ S, ∀ s, h s e=true
      · have eq (x : Fin m → Bool) : (∀ e ∈ S, ∀ i, (Fin.cons x h : History m (t+1)) i e=true) ↔ ∀ e ∈ S, x e=true := by
          exact ⟨fun z e he => z e he 0,fun z e he => Fin.cases (z e he) (past e he)⟩
        simp only [eq,mul_ite,mul_one,mul_zero]
        split
        · convert (clock_survive (survival dt w) S).trans (survival_product dt w S) using 2
          split <;> rfl
        · contradiction
      · have miss (x : Fin m → Bool) : ¬ ∀ e ∈ S, ∀ i, (Fin.cons x h : History m (t+1)) i e=true :=
          fun z => past (fun e he s => z e he s.succ)
        simp only [miss,past,ite_false,mul_zero,sum_const_zero]
    simp_rw [split]
    have scale (a : ℝ) (f : History m t → ℝ) : expected (survival dt w) (fun h => a*f h) =
        a*expected (survival dt w) f := by simp [expected,mul_left_comm,mul_sum]
    rw [scale,ih,← Real.exp_add]
    congr 1; push_cast; ring

end
end DistinctCycleLengths.Mesh.Cutoff
