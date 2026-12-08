import Q4.Candidate.DecisionVerifierOperationalPrimitives

/-!
Operational semantics for the finite closed verifier language.  The internal
ForAll/ForSum/ForList judgments are inference-rule schemata for a loop body;
every use in Execute is instantiated by an explicit finite BoolExpr judgment,
never an arbitrary executable function or unverified arithmetic oracle.
-/
namespace Q4.Candidate.DecisionVerifier.Program.Operational
open Q4.Candidate Q4.Candidate.DecisionVerifier
open Q4.Candidate.DecisionVerifier.Program
open BinaryWordArithmetic

inductive ReadColor (cert : Certificate) (i j : ℕ) : Bool → ℕ → Prop
  | intro (row : List Bool) (bit : Bool) (tr tc : ℕ)
      (hr : Read [] cert i row tr) (hc : Read false row j bit tc) :
      ReadColor cert i j bit (tr+tc)

theorem readColor_operational (cert : Certificate) (i j : ℕ) :
    ReadColor cert i j (readColor cert i j).value (readColor cert i j).steps :=
  ReadColor.intro _ _ _ _ (read_operational [] cert i)
    (read_operational false (readList [] cert i).value j)

inductive IntEval (x : WordInput) (e : Env) : IntExpr → SignedWord → ℕ → Prop
  | zero : IntEval x e .zero signedZero 1
  | num (s : Slot) (a : Axis) (p : WordPoint) (t : ℕ)
      (read : Read wordOrigin x.points (e.get s) p t) :
      IntEval x e (.num s a) (match a with | .x => p.1.num | .y => p.2.num) (t+1)
  | den (s : Slot) (a : Axis) (p : WordPoint) (t : ℕ)
      (read : Read wordOrigin x.points (e.get s) p t) :
      IntEval x e (.den s a) ⟨(match a with | .x => p.1.den | .y => p.2.den),[]⟩ (t+1)
  | sub (l r : IntExpr) (a b z : SignedWord) (ta tb tz : ℕ)
      (hl : IntEval x e l a ta) (hr : IntEval x e r b tb) (op : Subtract a b z tz) :
      IntEval x e (.sub l r) z (ta+tb+tz+1)
  | mul (l r : IntExpr) (a b z : SignedWord) (ta tb tz : ℕ)
      (hl : IntEval x e l a ta) (hr : IntEval x e r b tb) (op : SignedMultiply a b z tz) :
      IntEval x e (.mul l r) z (ta+tb+tz+1)

theorem int_operational (r : IntExpr) (x : WordInput) (e : Env) :
    IntEval x e r (r.runWord x e).result (r.runWord x e).steps := by
  induction r with
  | zero => exact .zero
  | num s a => cases a <;> exact .num s _ _ _ (read_operational wordOrigin x.points (e.get s))
  | den s a => cases a <;> exact .den s _ _ _ (read_operational wordOrigin x.points (e.get s))
  | sub l r ihl ihr => exact .sub l r _ _ _ _ _ _ ihl ihr (subtract_operational _ _)
  | mul l r ihl ihr => exact .mul l r _ _ _ _ _ _ ihl ihr (signedMultiply_operational _ _)

inductive BoolEval (x : WordInput) (cert : Certificate) (e : Env) : BoolExpr → Bool → ℕ → Prop
  | indexEq (a b : Slot) (r : Bool × Bool) (t : ℕ) (op : UnaryCompare (e.get a) (e.get b) r t) :
      BoolEval x cert e (.indexEq a b) r.2 t
  | indexLt (a b : Slot) (r : Bool × Bool) (t : ℕ) (op : UnaryCompare (e.get a) (e.get b) r t) :
      BoolEval x cert e (.indexLt a b) r.1 t
  | intZero (q : IntExpr) (v : SignedWord) (r : Bool × Bool) (t u : ℕ)
      (hq : IntEval x e q v t) (op : SignedCompare v signedZero r u) :
      BoolEval x cert e (.intZero q) r.2 (t+u+1)
  | intNeg (q : IntExpr) (v : SignedWord) (r : Bool × Bool) (t u : ℕ)
      (hq : IntEval x e q v t) (op : SignedCompare v signedZero r u) :
      BoolEval x cert e (.intNeg q) r.1 (t+u+1)
  | colorEq (a b c d : Slot) (r s : Bool) (t u : ℕ)
      (hr : ReadColor cert (e.get a) (e.get b) r t) (hs : ReadColor cert (e.get c) (e.get d) s u) :
      BoolEval x cert e (.colorEq a b c d) (r==s) (t+u+1)
  | and (a b : BoolExpr) (r s : Bool) (t u : ℕ)
      (ha : BoolEval x cert e a r t) (hb : BoolEval x cert e b s u) :
      BoolEval x cert e (.and a b) (r&&s) (t+u+1)
  | or (a b : BoolExpr) (r s : Bool) (t u : ℕ)
      (ha : BoolEval x cert e a r t) (hb : BoolEval x cert e b s u) :
      BoolEval x cert e (.or a b) (r||s) (t+u+1)
  | not (a : BoolExpr) (r : Bool) (t : ℕ) (ha : BoolEval x cert e a r t) :
      BoolEval x cert e (.not a) (!r) (t+1)

theorem bool_operational (b : BoolExpr) (x : WordInput) (cert : Certificate) (e : Env) :
    BoolEval x cert e b (b.runWord x cert e).value (b.runWord x cert e).steps := by
  induction b with
  | indexEq a b => exact .indexEq a b _ _ (unaryCompare_operational _ _)
  | indexLt a b => exact .indexLt a b _ _ (unaryCompare_operational _ _)
  | intZero q => exact .intZero q _ _ _ _ (int_operational q x e) (signedCompare_operational _ _)
  | intNeg q => exact .intNeg q _ _ _ _ (int_operational q x e) (signedCompare_operational _ _)
  | colorEq a b c d => exact .colorEq a b c d _ _ _ _ (readColor_operational _ _ _) (readColor_operational _ _ _)
  | and a b iha ihb => exact .and a b _ _ _ _ iha ihb
  | or a b iha ihb => exact .or a b _ _ _ _ iha ihb
  | not a iha => exact .not a _ _ iha

inductive ForAll (body : ℕ → Bool → ℕ → Prop) : ℕ → Bool → ℕ → Prop
  | zero : ForAll body 0 true 1
  | succ (n : ℕ) (a b : Bool) (t u : ℕ) (tail : ForAll body n a t) (head : body n b u) :
      ForAll body (n+1) (a&&b) (t+u+1)

inductive ForSum (body : ℕ → Counter → ℕ → Prop) : ℕ → Counter → ℕ → Prop
  | zero : ForSum body 0 [] 1
  | succ (n : ℕ) (a b r : Counter) (t u v : ℕ)
      (tail : ForSum body n a t) (head : body n b u) (append : Append b a r v) :
      ForSum body (n+1) r (t+u+v+1)

inductive ForList {α : Type*} (body : α → Bool → ℕ → Prop) : List α → Bool → ℕ → Prop
  | nil : ForList body [] true 1
  | cons (a : α) (as : List α) (r s : Bool) (t u : ℕ)
      (head : body a r t) (tail : ForList body as s u) :
      ForList body (a::as) (r&&s) (t+u+1)

theorem forall_operational (body : ℕ → Bool → ℕ → Prop) (N : ℕ)
    (f : Fin N → DecisionVerifier.Run Bool) (h : ∀i,body i.val (f i).value (f i).steps) :
    ForAll body N (allRun N f).value (allRun N f).steps := by
  induction N with
  | zero => exact .zero
  | succ N ih =>
    exact .succ N _ _ _ _ (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last N))

theorem forsum_operational (body : ℕ → Counter → ℕ → Prop) (N : ℕ)
    (f : Fin N → DecisionVerifier.Run Counter) (h : ∀i,body i.val (f i).value (f i).steps) :
    ForSum body N (sumUnary N f).value (sumUnary N f).steps := by
  induction N with
  | zero => exact .zero
  | succ N ih =>
    exact .succ N _ _ _ _ _ _ (ih (fun i => f i.castSucc) (fun i => h i.castSucc))
      (h (Fin.last N)) (append_operational _ _)

theorem forlist_operational {α : Type*} (body : α → Bool → ℕ → Prop) (f : α → DecisionVerifier.Run Bool)
    (as : List α) (h : ∀a∈as,body a (f a).value (f a).steps) :
    ForList body as (allListRun f as).value (allListRun f as).steps := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons a as _ _ _ _ (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

inductive ShapeRow (N : ℕ) (row : List Bool) : Bool → ℕ → Prop
  | intro (n : ℕ) (r : Bool × Bool) (t u : ℕ) (len : Length row n t) (cmp : UnaryCompare n N r u) :
      ShapeRow N row r.2 (t+u+1)

inductive Shape (N : ℕ) (cert : Certificate) : Bool → ℕ → Prop
  | intro (n : ℕ) (r : Bool × Bool) (rows : Bool) (tl tc tr : ℕ)
      (len : Length cert n tl) (cmp : UnaryCompare n N r tc)
      (all : ForList (ShapeRow N) cert rows tr) :
      Shape N cert (r.2&&rows) (tl+tc+tr+1)

inductive CountLeaf (x : WordInput) (cert : Certificate) (b : BoolExpr) (e : Env) : Counter → ℕ → Prop
  | intro (r : Bool) (t : ℕ) (eval : BoolEval x cert e b r t) :
      CountLeaf x cert b e (if r then [()] else []) (t+1)

inductive Threshold (as : Counter) (threshold : SignedWord) : Bool → ℕ → Prop
  | intro (a : Word) (t : SignedWord) (r : Bool × Bool) (ta tt tc : ℕ)
      (count : ToWord as a ta) (double : SignedMultiply signedTwo threshold t tt)
      (cmp : SignedCompare ⟨a,[]⟩ t r tc) :
      Threshold as threshold (r.1||r.2) (ta+tt+tc+1)

inductive DenominatorPoint (p : WordPoint) : Bool → ℕ → Prop
  | intro (a b : Bool × Bool) (ta tb : ℕ)
      (x : Compare [] p.1.den a ta) (y : Compare [] p.2.den b tb) :
      DenominatorPoint p (a.1&&b.1) (ta+tb+1)

/-- The execution judgment's leaves are finite syntax and the primitive rules
above.  There is no constructor accepting a semantic callback or cost oracle. -/
inductive Execute (x : WordInput) (cert : Certificate) (N : ℕ) : Code → Bool → ℕ → Prop
  | shape (r : Bool) (t : ℕ) (check : Shape N cert r t) :
      Execute x cert N .shape r t
  | pairs (b : BoolExpr) (r : Bool) (t : ℕ)
      (loop : ForAll (fun i => ForAll (fun j => BoolEval x cert ⟨i,j,0,0⟩ b) N)
        N r t) : Execute x cert N (.allPairs b) r t
  | triples (b : BoolExpr) (r : Bool) (t : ℕ)
      (loop : ForAll (fun i => ForAll (fun j => ForAll
        (fun k => BoolEval x cert ⟨i,j,k,0⟩ b) N) N)
        N r t) : Execute x cert N (.allTriples b) r t
  | quadruples (b : BoolExpr) (as : Counter) (r : Bool) (t u : ℕ)
      (loop : ForSum (fun i => ForSum (fun j => ForSum (fun k => ForSum
        (fun l => CountLeaf x cert b ⟨i,j,k,l⟩) N) N) N)
        N as t) (threshold : Threshold as x.threshold r u) :
      Execute x cert N (.countQuadruplesLE b) r (t+u+1)
  | and (a b : Code) (r s : Bool) (t u : ℕ)
      (left : Execute x cert N a r t) (right : Execute x cert N b s u) :
      Execute x cert N (.and a b) (r&&s) (t+u+1)

inductive Verifies (x : WordInput) (cert : Certificate) : Bool → ℕ → Prop
  | intro (N tn : ℕ) (valid result : Bool) (tv tr : ℕ)
      (size : Length x.points N tn)
      (format : ForList DenominatorPoint x.points valid tv)
      (program : Execute x cert N verifier result tr) :
      Verifies x cert (valid&&result) (tn+tv+tr+2)

theorem shape_operational (N : ℕ) (cert : Certificate) :
    Shape N cert (shapeWordRun N cert).value (shapeWordRun N cert).steps := by
  refine .intro _ _ _ _ _ _ (length_operational cert) (unaryCompare_operational _ _) ?_
  apply forlist_operational
  intro row _
  exact ShapeRow.intro _ _ _ _ (length_operational row) (unaryCompare_operational _ _)

theorem threshold_operational (as : Counter) (t : SignedWord) :
    Threshold as t (thresholdRun as t).value (thresholdRun as t).steps :=
  Threshold.intro _ _ _ _ _ _ (toWord_operational as) (signedMultiply_operational _ _) (signedCompare_operational _ _)

theorem code_operational (p : Code) (x : WordInput) (cert : Certificate) (N : ℕ) :
    Execute x cert N p (p.runWord x cert N).value (p.runWord x cert N).steps := by
  induction p with
  | shape => exact .shape _ _ (shape_operational _ _)
  | allPairs b =>
    apply Execute.pairs
    apply forall_operational
    intro i
    apply forall_operational
    intro j
    exact bool_operational b x cert _
  | allTriples b =>
    apply Execute.triples
    apply forall_operational
    intro i
    apply forall_operational
    intro j
    apply forall_operational
    intro k
    exact bool_operational b x cert _
  | countQuadruplesLE b =>
    refine Execute.quadruples b _ _ _ _ ?_ (threshold_operational _ _)
    apply forsum_operational
    intro i
    apply forsum_operational
    intro j
    apply forsum_operational
    intro k
    apply forsum_operational
    intro l
    exact CountLeaf.intro _ _ (bool_operational b x cert _)
  | and a b iha ihb => exact .and a b _ _ _ _ iha ihb

theorem verifier_operational (x : WordInput) (cert : Certificate) :
    Verifies x cert (wordVerifier x cert).value (wordVerifier x cert).steps := by
  refine .intro _ _ _ _ _ _ (length_operational x.points) ?_
    (code_operational verifier x cert (lengthRun x.points).value)
  apply forlist_operational
  intro p _
  exact DenominatorPoint.intro _ _ _ _ (compare_operational _ _) (compare_operational _ _)

/-- A legal operational derivation exists with the exact verified output and
with a polynomial transition bound, on every encoded input and certificate. -/
theorem operational_polynomial_verifier (x : WordInput) (cert : Certificate) :
    ∃r : Bool, ∃t : ℕ, Verifies x cert r t ∧
      (r=true ↔ x.raw.Valid ∧ verify x.raw.decode cert=true) ∧
      t ≤ verifierTimeConstant*(x.bits+certificateEncodingBits cert+1)^8 :=
  ⟨_,_,verifier_operational x cert,wordVerifier_correct x cert,wordVerifier_steps x cert⟩

end Q4.Candidate.DecisionVerifier.Program.Operational

#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.int_operational
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.bool_operational
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.code_operational
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.verifier_operational
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.operational_polynomial_verifier
