import Q4.Candidate.FiniteReindexing
import Q4.Candidate.ActualReductionValue

/-! The computable baseline is invariant under a permutation of program
indices. This closes the interface between an explicit list enumeration and
the historical finite-type enumeration used in the mathematical proof. -/
namespace Q4.Candidate.ProgramReindexing
open Q4.Candidate.ConvexSeparation Q4.Candidate.CompleteDrawing
open Q4.Candidate.CompleteClassEnergy Q4.Candidate.CompleteInput
open Q4.Candidate.ComputedBackground Q4.Candidate.ProposedPalette
open scoped BigOperators
variable {O B P S : ℕ}

def fanEquiv (e : Equiv.Perm (Fin P)) : (Fin B × Fin P) ≃ (Fin B × Fin P) :=
  Equiv.prodCongr (Equiv.refl _) e

theorem fans_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (t : Fin B × Fin P) :
    fans ys ts (rs ∘ e) t = fans ys ts rs (fanEquiv e t) := by
  rfl

theorem unary_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (tau : Fin B × Fin P → Bool) (x : Fin B × Fin O) (c : Bool) :
    unary ys ts (rs ∘ e) (tau ∘ fanEquiv e) x c = unary ys ts rs tau x c := by
  exact (fanEquiv e).sum_comp (fun t => atom ys ts rs (.inl x) (T t) c (tau t))

theorem gridValue_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (tau : Fin B × Fin P → Bool) (xi : Fin B × Fin O → Bool) :
    gridValue ys ts (rs ∘ e) (tau ∘ fanEquiv e) xi = gridValue ys ts rs tau xi := by
  unfold gridValue
  simp only [unary_comp]

theorem phaseValue_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) : phaseValue ys ts (rs ∘ e) = phaseValue ys ts rs := by
  have hf : fans ys ts (rs ∘ e) = fans ys ts rs ∘ fanEquiv e := by funext t; rfl
  simp only [phaseValue,delta,hf,gridValue_comp]

theorem fanValue_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) : fanValue ys ts (rs ∘ e) = fanValue ys ts rs := by
  have hinner (t : Fin B × Fin P) :
      (∑ u, atom ys ts (rs ∘ e) (T t) (T u) (fans ys ts (rs ∘ e) t)
        (fans ys ts (rs ∘ e) u)) =
      ∑ u, atom ys ts rs (T (fanEquiv e t)) (T u) (fans ys ts rs (fanEquiv e t))
        (fans ys ts rs u) :=
    (fanEquiv e).sum_comp (fun u => atom ys ts rs (T (fanEquiv e t)) (T u)
      (fans ys ts rs (fanEquiv e t)) (fans ys ts rs u))
  unfold fanValue
  simp only [hinner]
  congr 1
  exact (fanEquiv e).sum_comp (fun t => ∑ u, atom ys ts rs (T t) (T u)
    (fans ys ts rs t) (fans ys ts rs u))

theorem background_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (z : ℚ) :
    background ys ts (rs ∘ e) z = background ys ts rs z := by
  simp only [background,phaseValue_comp,fanValue_comp]

theorem paletteCost_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (site : Fin O → Site S) (f : Inner O) (c : Bool) :
    ComputedCore.paletteCost ys ts (rs ∘ e) site f c =
      ComputedCore.paletteCost ys ts rs site f c := rfl

theorem fanUnary_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (tau : Fin B × Fin P → Bool) (f : Inner O) (c : Bool) :
    ComputedCore.fanUnary ys ts (rs ∘ e) (tau ∘ fanEquiv e) f c =
      ComputedCore.fanUnary ys ts rs tau f c :=
  (fanEquiv e).sum_comp (fun t => atom ys ts rs (C f) (T t) c (tau t))

theorem coreUnary_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (site : Fin O → Site S) (tau : Fin B × Fin P → Bool)
    (f : Inner O) (c : Bool) :
    ComputedCore.unary ys ts (rs ∘ e) site (tau ∘ fanEquiv e) f c =
      ComputedCore.unary ys ts rs site tau f c := by
  simp only [ComputedCore.unary,paletteCost_comp,fanUnary_comp]

theorem coreBaseline_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (site : Fin O → Site S) (tau : Fin B × Fin P → Bool) :
    ComputedCore.baseline ys ts (rs ∘ e) site (tau ∘ fanEquiv e) =
      ComputedCore.baseline ys ts rs site tau := by
  unfold ComputedCore.baseline
  simp only [fanUnary_comp]
  rfl

theorem baseFloor_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (site : Fin O → Site S) (tau : Fin B × Fin P → Bool) :
    ComputedCore.baseFloor ys ts (rs ∘ e) site (tau ∘ fanEquiv e) =
      ComputedCore.baseFloor ys ts rs site tau := by
  simp only [ComputedCore.baseFloor,coreBaseline_comp,coreUnary_comp]

theorem baseline_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (site : Fin O → Site S) (D : ℕ) :
    ActualReductionValue.baseline ys ts (rs ∘ e) site D =
      ActualReductionValue.baseline ys ts rs site D := by
  have hf : fans ys ts (rs ∘ e) = fans ys ts rs ∘ fanEquiv e := by funext t; rfl
  simp only [ActualReductionValue.baseline,background_comp,hf,baseFloor_comp]

def vertexPermutation (O B : ℕ) (e : Equiv.Perm (Fin P)) : Equiv.Perm (Fin (O+B+P)) :=
  (vertexEquiv O B P).symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin O))
      (Equiv.sumCongr (Equiv.refl (Fin B)) e)).trans (vertexEquiv O B P))

theorem finCoordinates_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) :
    finCoordinates ys ts (rs ∘ e) = finCoordinates ys ts rs ∘ vertexPermutation O B e := by
  funext v
  simp only [finCoordinates,vertexPermutation,Function.comp_apply,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  cases (vertexEquiv O B P).symm v with
  | inl j => rfl
  | inr t => cases t <;> rfl

theorem decision_comp (ys : Fin O → ℚ) (ts : Fin B → ℚ) (rs : Fin P → Point)
    (e : Equiv.Perm (Fin P)) (K : ℤ) :
    (∃ chi : Inner (O+B+P) → Bool,
      (Q4.monoCount (plainPairs (finCoordinates ys ts (rs ∘ e))).toList chi : ℤ) ≤ K) ↔
    ∃ chi : Inner (O+B+P) → Bool,
      (Q4.monoCount (plainPairs (finCoordinates ys ts rs)).toList chi : ℤ) ≤ K := by
  rw [finCoordinates_comp]
  exact FiniteReindexing.decision_reindex _ _ K

#print axioms fans_comp
#print axioms phaseValue_comp
#print axioms fanValue_comp
#print axioms baseline_comp
#print axioms finCoordinates_comp
#print axioms decision_comp
end Q4.Candidate.ProgramReindexing
