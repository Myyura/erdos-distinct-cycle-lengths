import Q4.Candidate.ConstructionBitRecipeFields

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.CompleteDrawing Q4.Candidate.ConvexSeparation Q4.Candidate.DoubleCapGrid
open scoped BigOperators

def coefficientRun (s : PointStore) (B O : ℕ) (p : RawPoint) (i j : Fin O) : Run SignedWord :=
  let a := pointRead (O:=O) (B:=B) (P:=0) s (.inl i)
  let b := pointRead (O:=O) (B:=B) (P:=0) s (.inl j)
  let r := sumInt B (fun k =>
    let f := pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl k))
    let c := properCross p f.result a.result b.result
    let q := responseRun s B O p k
    ⟨if c.result then spinWord q.result else signedZero,f.steps+c.steps+q.steps+4⟩)
  charge r (a.steps+b.steps)

def coefficient {O B : ℕ} (ys : Fin O→ℚ) (p : Point) (i j : Fin O) : ℤ :=
  ∑k : Fin B,if ProperCross p (frame (frameParameter B k)) (original (ys i)) (original (ys j))
    then Q4.JointProbe.spin (ComputedRecipe.response ys p k) else 0

theorem coefficientRun_decode {O B : ℕ} (s : PointStore) (ys : Fin O→ℚ) (p : RawPoint) (i j : Fin O)
    (hp : p.Valid) (hv : s.Valid (O:=O) (B:=B) (P:=0))
    (hr : s.Realizes ys (frameParameter B) emptyPoints) :
    (coefficientRun s B O p i j).result.decode=coefficient (B:=B) ys p.decode i j := by
  simp only [coefficientRun,charge_decode,sumInt_decode,coefficient]
  apply Finset.sum_congr rfl
  intro k _
  have h := properCross_correct p (pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl k))).result
    (pointRead (O:=O) (B:=B) (P:=0) s (.inl i)).result
    (pointRead (O:=O) (B:=B) (P:=0) s (.inl j)).result hp (hv _) (hv _) (hv _)
  dsimp only [PointStore.Realizes] at hr
  simp only [hr,point,tag,ConvexSeparation.Vertex.point] at h
  simp only [h,responseRun_correct s ys p k hp hv hr]
  split_ifs <;> simp [spinWord_decode,signedZero_decode]

theorem coefficient_ordinary {O B r : ℕ} (d : OrdinaryResponse.Geometry B O r) (i j : Fin O) :
    coefficient (B:=B) d.ys (ordinary d.a d.mu) i j=ComputedRecipe.ordinaryCoefficient d (d.ys i) (d.ys j) := rfl

def coefficientBudget (N L : ℕ) : ℕ :=
  loopBudget N (N+crossingBudget L+responseBudget N L+6)+(2*N+2)+1

theorem coefficientRun_resources {B O : ℕ} (s : PointStore) (p : RawPoint) (i j : Fin O)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hp : p.Valid) (wp : p.width≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L) :
    Bounded (coefficientRun s B O p i j) (coefficientBudget N L) := by
  have ha := pointRead_steps s (Sum.inl i : Vertex O B 0)
  have hb := pointRead_steps s (Sum.inl j : Vertex O B 0)
  apply charge_bounded (T:=2*N+2) ?_ (by omega)
  apply (sumInt_bounded B (N+crossingBudget L+responseBudget N L+6) _ ?_).mono (loopBudget_mono hB (le_refl _))
  intro k
  have hf := pointRead_steps s (Sum.inr (Sum.inl k) : Vertex O B 0)
  have hc := properCross_steps p (pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl k))).result
    (pointRead (O:=O) (B:=B) (P:=0) s (.inl i)).result
    (pointRead (O:=O) (B:=B) (P:=0) s (.inl j)).result
    L hL hp (hv _) (hv _) (hv _) wp (hw _) (hw _) (hw _)
  have hr := responseRun_steps s p k N L hB hO hs hL hp wp hv hw
  constructor
  · dsimp only
    split_ifs
    · rw [spinWord_width]; omega
    · change 0≤_; omega
  · dsimp only; omega

def ordinaryWeightRun (s : PointStore) (B O : ℕ) (p : RawPoint) (i j : Fin O)
    (negative : Bool) : Run SignedWord :=
  let r := coefficientRun s B O p i j
  ⟨if negative then negWord r.result else r.result,r.steps+1⟩

theorem ordinaryWeightRun_decode {O B : ℕ} (s : PointStore) (ys : Fin O→ℚ) (p : RawPoint)
    (i j : Fin O) (negative : Bool) (hp : p.Valid) (hv : s.Valid (O:=O) (B:=B) (P:=0))
    (hr : s.Realizes ys (frameParameter B) emptyPoints) :
    (ordinaryWeightRun s B O p i j negative).result.decode=
      if negative then -coefficient (B:=B) ys p.decode i j else coefficient (B:=B) ys p.decode i j := by
  dsimp only [ordinaryWeightRun]
  split_ifs <;> simp only [negWord_decode,coefficientRun_decode s ys p i j hp hv hr]

theorem ordinaryWeightRun_resources {B O : ℕ} (s : PointStore) (p : RawPoint) (i j : Fin O)
    (negative : Bool) (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hp : p.Valid) (wp : p.width≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L) :
    Bounded (ordinaryWeightRun s B O p i j negative) (coefficientBudget N L+1) := by
  have h := coefficientRun_resources s p i j N L hB hO hs hL hp wp hv hw
  constructor
  · dsimp only [ordinaryWeightRun]
    split_ifs <;> simpa only [negWord_width] using h.1.trans (Nat.le_succ _)
  · exact Nat.add_le_add_right h.2 1

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.coefficientRun_decode
#print axioms Q4.Candidate.ConstructionBitRecipeFields.ordinaryWeightRun_resources
