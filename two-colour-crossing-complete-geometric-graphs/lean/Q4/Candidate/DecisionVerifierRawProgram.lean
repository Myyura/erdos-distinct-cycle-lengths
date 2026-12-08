import Q4.Candidate.DecisionVerifierProgram

/-! Representation-independent semantics of the closed verifier.  Rational
coordinates are supplied as explicit signed numerators and positive natural
denominators, with no reducedness requirement.  The interpreter performs integer
arithmetic on that representation; conversion to `Rat` is only its specification.
-/
namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate.ConvexSeparation Q4.Candidate.DecisionVerifier

abbrev RawRat := ℤ × ℕ
abbrev RawPoint := RawRat × RawRat

def RawRat.decode (q : RawRat) : ℚ := (q.1:ℚ)/(q.2:ℚ)
def RawPoint.decode (p : RawPoint) : Point := (p.1.decode,p.2.decode)

def rawOrigin : RawPoint := ((0,1),(0,1))

structure RawInput where
  points : List RawPoint
  threshold : ℤ
  deriving Repr

def RawInput.decode (x : RawInput) : Input :=
  ⟨x.points.map RawPoint.decode,x.threshold⟩

def RawInput.Valid (x : RawInput) : Prop :=
  ∀p∈x.points, 0<p.1.2 ∧ 0<p.2.2

def rawPointAt (x : RawInput) (e : Env) (s : Slot) : RawPoint :=
  (x.points[e.get s]?).getD rawOrigin

def rawCoordAt (x : RawInput) (e : Env) (s : Slot) : Axis → RawRat
  | .x => (rawPointAt x e s).1
  | .y => (rawPointAt x e s).2

theorem rawPointAt_decode (x : RawInput) (e : Env) (s : Slot) :
    (rawPointAt x e s).decode=pointAt x.decode e s := by
  simp only [rawPointAt,pointAt,RawInput.decode,List.getElem?_map]
  cases h : x.points[e.get s]? with
  | none => simp [rawOrigin,RawPoint.decode,RawRat.decode]
  | some p => rfl

theorem rawCoordAt_decode (x : RawInput) (e : Env) (s : Slot) (a : Axis) :
    (rawCoordAt x e s a).decode=coordAt x.decode e s a := by
  have h := rawPointAt_decode x e s
  cases a
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem rawCoordAt_den_pos (x : RawInput) (hx : x.Valid) (e : Env) (s : Slot) (a : Axis) :
    0 < (rawCoordAt x e s a).2 := by
  have h : 0<(rawPointAt x e s).1.2 ∧ 0<(rawPointAt x e s).2.2 := by
    unfold rawPointAt
    cases he : x.points[e.get s]? with
    | none => simp [rawOrigin]
    | some p => exact hx p (List.mem_of_getElem? he)
  cases a
  · exact h.1
  · exact h.2

def IntExpr.evalRaw (x : RawInput) (e : Env) : IntExpr → ℤ
  | .zero => 0
  | .num s a => (rawCoordAt x e s a).1
  | .den s a => ((rawCoordAt x e s a).2:ℤ)
  | .sub l r => l.evalRaw x e-r.evalRaw x e
  | .mul l r => l.evalRaw x e*r.evalRaw x e

theorem RatExpr.raw_den_positive (r : RatExpr) (x : RawInput) (hx : x.Valid) (e : Env) :
    0 < r.compile.2.evalRaw x e := by
  induction r with
  | coord s a =>
    simp only [compile,IntExpr.evalRaw]
    exact_mod_cast rawCoordAt_den_pos x hx e s a
  | sub l r ihl ihr => exact mul_pos ihl ihr
  | mul l r ihl ihr => exact mul_pos ihl ihr

theorem RatExpr.compile_raw_correct (r : RatExpr) (x : RawInput) (hx : x.Valid) (e : Env) :
    (r.compile.1.evalRaw x e : ℚ)/(r.compile.2.evalRaw x e : ℚ) = r.eval x.decode e := by
  induction r with
  | coord s a =>
    simp only [compile,IntExpr.evalRaw,eval,Int.cast_natCast]
    exact rawCoordAt_decode x e s a
  | sub l r ihl ihr =>
    have hl : (l.compile.2.evalRaw x e : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (l.raw_den_positive x hx e))
    have hr : (r.compile.2.evalRaw x e : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (r.raw_den_positive x hx e))
    simp only [compile,IntExpr.evalRaw,eval,Int.cast_sub,Int.cast_mul]
    rw [←ihl,←ihr]
    field_simp
  | mul l r ihl ihr =>
    simp only [compile,IntExpr.evalRaw,eval,Int.cast_mul]
    rw [←ihl,←ihr]
    ring

theorem RatExpr.raw_num_eq_zero (r : RatExpr) (x : RawInput) (hx : x.Valid) (e : Env) :
    r.compile.1.evalRaw x e = 0 ↔ r.eval x.decode e = 0 := by
  have hd : (r.compile.2.evalRaw x e : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (r.raw_den_positive x hx e))
  rw [←r.compile_raw_correct x hx e,div_eq_zero_iff,or_iff_left hd]
  norm_cast

theorem RatExpr.raw_num_lt_zero (r : RatExpr) (x : RawInput) (hx : x.Valid) (e : Env) :
    r.compile.1.evalRaw x e < 0 ↔ r.eval x.decode e < 0 := by
  have hd : (0:ℚ) < r.compile.2.evalRaw x e := by exact_mod_cast r.raw_den_positive x hx e
  rw [←r.compile_raw_correct x hx e,div_lt_iff₀ hd]
  simp only [zero_mul]
  norm_cast

def BoolExpr.evalRaw (x : RawInput) (cert : Certificate) (e : Env) : BoolExpr → Bool
  | .indexEq a b => decide (e.get a=e.get b)
  | .indexLt a b => decide (e.get a<e.get b)
  | .intZero r => decide (r.evalRaw x e=0)
  | .intNeg r => decide (r.evalRaw x e<0)
  | .colorEq a b c d => decide (tableColor cert (e.get a) (e.get b)=tableColor cert (e.get c) (e.get d))
  | .and l r => l.evalRaw x cert e && r.evalRaw x cert e
  | .or l r => l.evalRaw x cert e || r.evalRaw x cert e
  | .not b => !(b.evalRaw x cert e)

theorem pointEqual_raw_correct (x : RawInput) (hx : x.Valid) (cert : Certificate) (e : Env) (a b : Slot) :
    (pointEqual a b).evalRaw x cert e = true ↔ pointAt x.decode e a=pointAt x.decode e b := by
  simp only [pointEqual,BoolExpr.evalRaw,Bool.and_eq_true,decide_eq_true_eq,
    RatExpr.raw_num_eq_zero _ x hx,RatExpr.eval,coordAt,sub_eq_zero]
  exact Prod.ext_iff.symm

theorem pairBody_raw_correct (x : RawInput) (hx : x.Valid) (cert : Certificate) (e : Env) :
    pairBody.evalRaw x cert e = pairBody.eval x.decode cert e := by
  apply Bool.eq_iff_iff.mpr
  rw [pairBody_correct]
  simp only [pairBody,BoolExpr.evalRaw,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    decide_eq_true_eq]
  simp only [pointEqual_raw_correct x hx,Env.get]

theorem tripleBody_raw_correct (x : RawInput) (hx : x.Valid) (cert : Certificate) (e : Env) :
    tripleBody.evalRaw x cert e = tripleBody.eval x.decode cert e := by
  apply Bool.eq_iff_iff.mpr
  rw [tripleBody_correct]
  simp only [tripleBody,BoolExpr.evalRaw,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    decide_eq_true_eq]
  simp only [RatExpr.raw_num_eq_zero _ x hx,orientation_eval,Env.get]

theorem crossBody_raw_correct (x : RawInput) (hx : x.Valid) (cert : Certificate) (e : Env) :
    crossBody.evalRaw x cert e = crossBody.eval x.decode cert e := by
  apply Bool.eq_iff_iff.mpr
  rw [crossBody_correct]
  simp only [crossBody,BoolExpr.evalRaw,Bool.and_eq_true,decide_eq_true_eq]
  simp only [RatExpr.raw_num_lt_zero _ x hx,RatExpr.eval,orientation_eval,Env.get,ProperCross]

def Code.evalRaw (x : RawInput) (c : Certificate) : Code → Bool
  | .shape => certificateShape x.points.length c
  | .allPairs b => allLoop x.points.length (fun i => allLoop x.points.length
      (fun j => b.evalRaw x c ⟨i.val,j.val,0,0⟩))
  | .allTriples b => allLoop x.points.length (fun i => allLoop x.points.length
      (fun j => allLoop x.points.length (fun k => b.evalRaw x c ⟨i.val,j.val,k.val,0⟩)))
  | .countQuadruplesLE b => decide ((sumLoop x.points.length (fun i => sumLoop x.points.length
      (fun j => sumLoop x.points.length (fun k => sumLoop x.points.length
        (fun l => if b.evalRaw x c ⟨i.val,j.val,k.val,l.val⟩ then 1 else 0)))) : ℤ) ≤ 2*x.threshold)
  | .and l r => l.evalRaw x c && r.evalRaw x c

private theorem loop2_congr (n m : ℕ) (h : n=m) (f : ℕ → ℕ → Bool) :
    allLoop n (fun i => allLoop n (fun j => f i.val j.val)) =
      allLoop m (fun i => allLoop m (fun j => f i.val j.val)) := by subst m; rfl
private theorem loop3_congr (n m : ℕ) (h : n=m) (f : ℕ → ℕ → ℕ → Bool) :
    allLoop n (fun i => allLoop n (fun j => allLoop n (fun k => f i.val j.val k.val))) =
      allLoop m (fun i => allLoop m (fun j => allLoop m (fun k => f i.val j.val k.val))) := by subst m; rfl
private theorem sum4_congr (n m : ℕ) (h : n=m) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    sumLoop n (fun i => sumLoop n (fun j => sumLoop n (fun k => sumLoop n (fun l => f i.val j.val k.val l.val)))) =
      sumLoop m (fun i => sumLoop m (fun j => sumLoop m (fun k => sumLoop m (fun l => f i.val j.val k.val l.val)))) := by subst m; rfl

theorem verifier_raw_eval (x : RawInput) (hx : x.Valid) (c : Certificate) :
    verifier.evalRaw x c = verify x.decode c := by
  rw [←verifier_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [verifier,Code.evalRaw,Code.eval,Bool.and_eq_true,decide_eq_true_eq]
  simp only [pairBody_raw_correct x hx,tripleBody_raw_correct x hx,crossBody_raw_correct x hx]
  have hn : x.points.length=x.decode.points.length := by simp [RawInput.decode]
  rw [loop2_congr _ _ hn (fun i j => pairBody.eval x.decode c ⟨i,j,0,0⟩),
    loop3_congr _ _ hn (fun i j k => tripleBody.eval x.decode c ⟨i,j,k,0⟩),
    sum4_congr _ _ hn (fun i j k l => if crossBody.eval x.decode c ⟨i,j,k,l⟩ then 1 else 0)]
  simp only [RawInput.decode,List.length_map]

/-- Every rational list admits this representation, with positive denominators.
This is an encoding existence theorem, not a runtime normalization procedure. -/
def encodeRaw (x : Input) : RawInput :=
  ⟨x.points.map (fun p => ((p.1.num,p.1.den),(p.2.num,p.2.den))),x.threshold⟩

theorem encodeRaw_valid (x : Input) : (encodeRaw x).Valid := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨q.1.den_pos,q.2.den_pos⟩

theorem encodeRaw_decode (x : Input) : (encodeRaw x).decode=x := by
  cases x with
  | mk ps k =>
    simp only [encodeRaw,RawInput.decode,List.map_map]
    have hf : (RawPoint.decode ∘ fun p : Point => ((p.1.num,p.1.den),(p.2.num,p.2.den)))=id := by
      funext p
      simp [RawPoint.decode,RawRat.decode,Rat.num_div_den]
    simp [hf]

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.RatExpr.compile_raw_correct
#print axioms Q4.Candidate.DecisionVerifier.Program.verifier_raw_eval
#print axioms Q4.Candidate.DecisionVerifier.Program.encodeRaw_valid
#print axioms Q4.Candidate.DecisionVerifier.Program.encodeRaw_decode
