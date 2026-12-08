import Q4.Candidate.ConstructionBitBaselineResources
import Q4.Candidate.CatalogTargets

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.ConstructionBitBaseline

def twoPowerRun : ℕ→Run SignedWord
  | 0 => oneRun
  | n+1 => twiceRun (twoPowerRun n)
@[simp] theorem twoPowerRun_decode (n : ℕ) : (twoPowerRun n).result.decode=(2:ℤ)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [twoPowerRun,twiceRun_decode,ih,pow_succ,mul_comm]
def twoPowerBudget : ℕ→ℕ
  | 0 => 1
  | n+1 => joinBudget (twoPowerBudget n)
theorem twoPowerRun_resources (n : ℕ) : Bounded (twoPowerRun n) (twoPowerBudget n) := by
  induction n with
  | zero => exact ⟨by decide,by decide⟩
  | succ n ih => exact twiceRun_bounded ih

/-- The prescribed A and T are computed from unary source/point counts;
neither target is supplied as a signed arithmetic oracle. -/
def targetsRun (S O : ℕ) : Run (SignedWord×SignedWord) :=
  let a := mulRun (mulRun (twoPowerRun 26) (addRun (natRun S) oneRun))
    (mulRun (natRun O) (natRun O))
  let t := mulRun (twoPowerRun 13) (mulRun (natRun O) (natRun O))
  ⟨(a.result,t.result),a.steps+t.steps+1⟩

theorem targetsRun_decode (S O : ℕ) :
    (targetsRun S O).result.1.decode=CatalogTargets.amplitude S O ∧
    (targetsRun S O).result.2.decode=CatalogTargets.increment O := by
  simp only [targetsRun,mulRun_decode,addRun_decode,twoPowerRun_decode,natRun_decode,oneRun_decode,
    CatalogTargets.amplitude,CatalogTargets.increment]
  constructor <;> ring

def targetsBase (N : ℕ) : ℕ := loopBudget N 1+twoPowerBudget 26+twoPowerBudget 13+1
def targetsBudget (N : ℕ) : ℕ :=
  let K := targetsBase N
  mulBudget (mulBudget (K+joinBudget K)+mulBudget K)+mulBudget (K+mulBudget K)+1

theorem targetsRun_resources (S O N : ℕ) (hS : S≤N) (hO : O≤N) :
    (targetsRun S O).result.1.width≤targetsBudget N ∧
    (targetsRun S O).result.2.width≤targetsBudget N ∧
    (targetsRun S O).steps≤targetsBudget N := by
  let K := targetsBase N
  have hs : Bounded (natRun S) K := (natRun_bounded S N hS).mono (by dsimp [K,targetsBase]; omega)
  have ho : Bounded (natRun O) K := (natRun_bounded O N hO).mono (by dsimp [K,targetsBase]; omega)
  have h26 : Bounded (twoPowerRun 26) K := (twoPowerRun_resources 26).mono (by dsimp [K,targetsBase]; omega)
  have h13 : Bounded (twoPowerRun 13) K := (twoPowerRun_resources 13).mono (by dsimp [K,targetsBase]; omega)
  have h1 : Bounded oneRun K := (show Bounded oneRun 1 from ⟨by decide,by decide⟩).mono (by dsimp [K,targetsBase]; omega)
  have hadd := addRun_bounded (natRun S) oneRun K hs h1
  have hsq := mulRun_bounded (natRun O) (natRun O) K ho ho
  have ha := mulRun_bound2 (mulRun_bound2 h26 hadd) hsq
  have ht := mulRun_bound2 h13 hsq
  dsimp only [targetsRun,targetsBudget]
  change _≤mulBudget (mulBudget (K+joinBudget K)+mulBudget K)+mulBudget (K+mulBudget K)+1 ∧ _
  constructor
  · exact ha.1.trans (by omega)
  constructor
  · exact ht.1.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  · nlinarith [ha.2,ht.2]

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.targetsRun_decode
#print axioms Q4.Candidate.ConstructionBitRecipeFields.targetsRun_resources
