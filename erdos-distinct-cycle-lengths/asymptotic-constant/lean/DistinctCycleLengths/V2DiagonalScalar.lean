module
public import DistinctCycleLengths.V2KernelTable
public import DistinctCycleLengths.V2DiagonalDiagrams

/-! Diagonal payments need one slope and the expected intercept of the two states.
Certified points can therefore be reused across physical graphs and interpolated
without recomputing the four rational coordinates on each cycle. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
open Finset Mesh Mesh.Subdivision
noncomputable section

def Attains (w h : ℚ) : Prop :=
  ∃ x : Pair, Mixture Atom x ∧ (∀ s, (x s).weight = w) ∧
    (h : ℝ) ≤ (mean probability (x true) (x false)).height

theorem fromPair {q : QPair} (ok : Usable q) {w h : ℚ}
    (weights : (q true).1 = w ∧ (q false).1 = w)
    (height : h ≤ probability * (q true).2 + (1-probability) * (q false).2) :
    Attains w h := by
  obtain ⟨x,pure,hx⟩ := ok
  refine ⟨x,pure,?_,?_⟩
  · intro s
    cases s
    · rw [←(hx false).1, weights.2]
    · rw [←(hx true).1, weights.1]
  · have h' := (Rat.cast_le (K := ℝ)).mpr height
    push_cast at h'
    refine h'.trans (add_le_add (mul_le_mul_of_nonneg_left (hx true).2 ?_)
      (mul_le_mul_of_nonneg_left (hx false).2 ?_))
    all_goals norm_num [probability]

theorem interpolate {w h v k t : ℚ} (a : Attains w h) (b : Attains v k)
    (lo : 0 ≤ t) (hi : t ≤ 1) {u y : ℚ} (slope : u = t*w+(1-t)*v)
    (gain : y ≤ t*h+(1-t)*k) : Attains u y := by
  obtain ⟨x,ax,wx,hx⟩ := a
  obtain ⟨z,az,wz,hz⟩ := b
  have l : 0 ≤ (t:ℝ) := by exact_mod_cast lo
  have r : (t:ℝ) ≤ 1 := by exact_mod_cast hi
  refine ⟨blend t x z,.mix l r ax az,?_,?_⟩
  · intro s
    rw [slope]; simp [blend,mean,wx,wz]
  · have hy := (Rat.cast_le (K := ℝ)).mpr gain
    push_cast at hy
    refine (hy.trans (add_le_add (mul_le_mul_of_nonneg_left hx l)
      (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr r)))).trans_eq ?_
    simp only [blend,mean]; ring

structure Knot where
  w : ℚ
  h : ℚ
  deriving DecidableEq

theorem finite_payment {m n k : ℕ} (G : Edges m n) (S : Fin k → Finset (Fin m))
    (w h : Fin k → ℚ) (cycle : ∀ i, S i ∈ cycles G) (inj : Function.Injective S)
    (point : ∀ i, Attains (w i) (h i))
    (unit : ∀ e, (∑ i, if e ∈ S i then w i else 0) = 1)
    (budget : 2*((m:ℚ)-n+1) ≤ ∑ i, h i) : Coverage G stateMass kernelPaying := by
  choose x pure wx hx using point
  let D : Payment G := {
    I := Fin k, finite := inferInstance, edges := S,
    valid := fun i => (EarCount.abstract_circuit_iff G _).mpr ((mem_cycles_iff G _).mp (cycle i)),
    unique := inj, label := fun i s => x i (stateIndex s) }
  refine ⟨D,?_,?_,?_⟩
  · intro s e
    have he := congrArg (fun q : ℚ => (q:ℝ)) (unit e)
    simpa [D,Payment.load,wx,apply_ite Rat.cast] using he
  · intro i
    have eq : statesOf (D.label i) = x i := by funext s; cases s <;> rfl
    unfold kernelPaying; rw [eq]; exact pure i
  · have hb := (Rat.cast_le (K := ℝ)).mpr budget
    push_cast at hb
    simp only [Payment.Pays,Fintype.card_fin]
    apply (hb.trans (sum_le_sum (fun i _ => hx i))).trans_eq
    simp only [Payment.height,D,Fin.sum_univ_two,mean]
    simp [stateMass,stateIndex,sum_add_distrib,mul_sum]
end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
