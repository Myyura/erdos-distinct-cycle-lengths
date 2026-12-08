module
public import DistinctCycleLengths.V2RationalAtoms
public import DistinctCycleLengths.V2FiniteKernelRows
public import DistinctCycleLengths.V2TraceCycle

/-! A rational table on distinct physical cycles. Atom realizations may
increase the stated intercept while preserving both edge loads. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.Subdivision
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev QR := QPoint × QPoint
def pairOf (q : QR) : QPair := fun s => if s then q.1 else q.2

inductive MixCode where
  | atom (index : ℕ)
  | blend (u : ℚ) (left right : MixCode)

def MixCode.value (P : ℕ → QR) : MixCode → QR
  | .atom k => P k
  | .blend u l r =>
    let b := qBlend u (pairOf (l.value P)) (pairOf (r.value P))
    (b true,b false)

def MixCode.valid : MixCode → Bool
  | .atom _ => true
  | .blend u l r => decide (0 ≤ u ∧ u ≤ 1) && l.valid && r.valid

theorem MixCode.sound (P : ℕ → QR) (h : ∀ i, Usable (pairOf (P i))) (c : MixCode) (ok : c.valid=true) :
    Usable (pairOf (c.value P)) := by
  induction c with
  | atom i => exact h i
  | blend u l r il ir =>
    simp only [MixCode.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have z := usable_blend ok.1.1.1 ok.1.1.2 (il ok.1.2) (ir ok.2)
    rw [show pairOf ((MixCode.blend u l r).value P) = qBlend u (pairOf (l.value P)) (pairOf (r.value P)) from funext (fun s => by cases s <;> rfl)]
    exact z

structure KRow (m n : ℕ) where
  edges : Finset (Fin m)
  start : Fin n
  walk : List (Fin m × Fin n)
  mix : MixCode
  prices : QR

def KRow.valid {m n} (G : Edges m n) (P : ℕ → QR) (r : KRow m n) : Bool :=
  cycleTrace G r.edges r.start r.walk && r.mix.valid && decide (r.mix.value P = r.prices)

def rowLoad {m n k} (rows : Fin k → KRow m n) (s : Fin 2) (e : Fin m) : ℚ :=
  ∑ i, if e∈(rows i).edges then (pairOf (rows i).prices (stateIndex s)).1 else 0

def rowHeight {m n k} (rows : Fin k → KRow m n) : ℚ :=
  ∑ s : Fin 2, cellMass s * ∑ i, (pairOf (rows i).prices (stateIndex s)).2

theorem physical_table {m n k} (G : Edges m n) (P : ℕ → QR) (hu : ∀ i, Usable (pairOf (P i)))
    (rows : Fin k → KRow m n) (valid : ∀ i,(rows i).valid G P=true)
    (unique : Function.Injective (fun i => (rows i).edges))
    (load : ∀ s e, rowLoad rows s e=1) (height : 2*((m:ℚ)-n+1) ≤ rowHeight rows) :
    Coverage G stateMass kernelPaying := by
  have checks (i) := valid i
  simp only [KRow.valid,Bool.and_eq_true,decide_eq_true_eq] at checks
  have usable (i) : Usable (pairOf (rows i).prices) := (checks i).2 ▸ (rows i).mix.sound P hu (checks i).1.2
  choose X pure Xval using usable
  let D : Payment G := {
    I := Fin k, finite := inferInstance, edges := fun i => (rows i).edges,
    valid := fun i => (EarCount.abstract_circuit_iff G _).mpr ((mem_cycles_iff G _).mp (cycleTrace_sound (checks i).1.1)),
    unique := unique, label := fun i s => X i (stateIndex s) }
  refine ⟨D,?_,?_,?_⟩
  · intro s e
    have q := congrArg (fun q : ℚ => (q:ℝ)) (load s e)
    simp only [rowLoad,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one] at q
    unfold Payment.load
    convert! q using 2
    rename_i i _
    by_cases he : e∈(rows i).edges <;> simp [he,D,(Xval i (stateIndex s)).1]
  · intro i
    have eq : statesOf (D.label i) = X i := by funext s; cases s <;> rfl
    unfold kernelPaying; rw [eq]; exact pure i
  · have q := (Rat.cast_le (K := ℝ)).mpr height
    push_cast [rowHeight] at q
    have eq (s : Fin 2) : (cellMass s:ℝ) = stateMass s := by fin_cases s <;> simp [cellMass,stateMass]
    simp_rw [eq] at q
    simp only [Payment.Pays,Fintype.card_fin]
    apply q.trans
    apply sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (by fin_cases s <;> norm_num [stateMass,probability])
    exact sum_le_sum (fun i _ => (Xval i (stateIndex s)).2)

end
end DistinctCycleLengths.V2.TwoState.Hull
