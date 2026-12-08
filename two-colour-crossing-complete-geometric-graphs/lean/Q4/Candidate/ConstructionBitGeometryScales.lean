import Q4.Candidate.ConstructionBitGeometry

/-! Charged generation of the macro-spacing expression and execution of the
actual common geometric scales. The finite input table and every formula
input register contain unreduced binary-word rationals. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.InsertionBit Q4.Candidate.GeometryBitExpressions
open Q4.Candidate.MacroSpacingBits

def gapCodesRun (m : ℕ) : Run (List Expr) :=
  let is := finRangeRun m
  let es := flatMapRun (fun i => mapRun (fun j => (⟨gapCode i.val j.val,11⟩ : Run Expr)) is.result) is.result
  ⟨es.result,is.steps+es.steps+2⟩

theorem gapCodesRun_result (m : ℕ) : (gapCodesRun m).result=gapCodes m := by
  simp [gapCodesRun,flatMapRun_result,mapRun_result,finRangeRun_result,gapCodes]

theorem gapCodesRun_steps (m : ℕ) : (gapCodesRun m).steps≤30*(m+1)^2 := by
  have hi := finRangeRun_steps m
  have hr (i : Fin m) := mapRun_steps (fun j : Fin m => (⟨gapCode i.val j.val,11⟩ : Run Expr))
    (finRangeRun m).result 11 (by simp)
  have hr' (i : Fin m) : (mapRun (fun j : Fin m => (⟨gapCode i.val j.val,11⟩ : Run Expr))
      (finRangeRun m).result).steps≤m*13+1 := by
    simpa [finRangeRun_result] using hr i
  have hf := flatMapRun_steps (fun i => mapRun (fun j : Fin m => (⟨gapCode i.val j.val,11⟩ : Run Expr))
    (finRangeRun m).result) (finRangeRun m).result (m*13+1) m
    (fun i _ => hr' i) (by simp [mapRun_result,finRangeRun_result])
  rw [show (finRangeRun m).result.length=m by simp [finRangeRun_result]] at hf
  simp only [gapCodesRun]
  nlinarith

def minCodeRun (seed : Expr) : List Expr → Run Expr
  | [] => ⟨seed,1⟩
  | e::es => let r := minCodeRun seed es; ⟨.app .min e r.result,r.steps+2⟩

theorem minCodeRun_result (seed : Expr) (es : List Expr) : (minCodeRun seed es).result=minExpr seed es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [minCodeRun,minExpr,ih]

theorem minCodeRun_steps (seed : Expr) (es : List Expr) : (minCodeRun seed es).steps=2*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [minCodeRun,ih]; omega

def spacingCodeRun (m : ℕ) : Run Expr :=
  let gs := gapCodesRun m
  let r := minCodeRun .one gs.result
  ⟨r.result,gs.steps+r.steps+2⟩

theorem spacingCodeRun_result (m : ℕ) : (spacingCodeRun m).result=spacingCode m := by
  simp [spacingCodeRun,minCodeRun_result,gapCodesRun_result,spacingCode]

theorem spacingCodeRun_steps (m : ℕ) : (spacingCodeRun m).steps≤40*(m+1)^2 := by
  have hg := gapCodesRun_steps m
  simp only [spacingCodeRun,minCodeRun_steps,gapCodesRun_result,gapCodes_length]
  nlinarith

def spacing (xs : List RawRat) : Run RawRat :=
  let e := spacingCodeRun xs.length
  let r := eval xs e.result
  ⟨r.result,e.steps+r.steps+xs.length+3⟩

def spacingBudget (m L : ℕ) : ℕ :=
  5000*(12*m*m+1)*(m+2*L+2)^2+40*(m+1)^2+m+3

theorem spacing_decode (xs : List RawRat) (hv : ∀x∈xs,x.Valid) :
    (spacing xs).result.decode=Q4.Candidate.OrdinaryNonincident.macroSpacing (xs.map RawRat.decode).toFinset := by
  simp only [spacing,spacingCodeRun_result]
  exact (eval_correct xs hv _).trans (spacing_semantics xs)

theorem spacing_resources (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) :
    (spacing xs).result.Valid ∧ (spacing xs).result.width≤2*L+1 ∧
    (spacing xs).steps≤spacingBudget xs.length L := by
  have h := spacing_run xs L hL hv hw
  have hc := spacingCodeRun_steps xs.length
  simp only [spacing,spacingCodeRun_result,spacingBudget]
  exact ⟨h.2.1,h.2.2.1,by omega⟩

structure Scales where
  table : List RawRat
  delta : RawRat
  mu : RawRat
  tau : RawRat
  deriving Repr

def scales (S D W B : ℕ) : Run Scales :=
  let ms := macros S D
  let d := spacing ms.result
  let w := natural W
  let b := natural B
  let mu := formula .programScale [d.result,w.result]
  let tau := formula .cloneScale [mu.result,d.result,b.result]
  ⟨⟨ms.result,d.result,mu.result,tau.result⟩,
    ms.steps+d.steps+w.steps+b.steps+mu.steps+tau.steps+10⟩

theorem scales_decode (n q D W B : ℕ) :
    ((scales (n*q) D W B).result.table.map RawRat.decode).toFinset=Q4.Candidate.ComputedGeometry.macros n q D ∧
    (scales (n*q) D W B).result.delta.decode=Q4.Candidate.ComputedGeometry.macroSpacing (Q4.Candidate.ComputedGeometry.macros n q D) ∧
    (scales (n*q) D W B).result.mu.decode=Q4.Candidate.ComputedGeometry.programScale (Q4.Candidate.ComputedGeometry.macros n q D) W ∧
    (scales (n*q) D W B).result.tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros n q D) W B := by
  let ms := macros (n*q) D
  let d := spacing ms.result
  have hd := spacing_resources ms.result (meshWidth (n*q+D)) (by dsimp [meshWidth]; omega)
    (macros_valid _ _) (macros_width _ _)
  change d.result.Valid ∧ d.result.width≤2*meshWidth (_+D)+1 ∧
    d.steps≤spacingBudget ms.result.length (meshWidth (_+D)) at hd
  have hvmu : ∀x∈[d.result,(natural W).result],x.Valid := by simp [hd.1,natural_valid]
  have hmu := formula_decode .programScale [d.result,(natural W).result] hvmu
  rw [code,programScale_semantics] at hmu
  simp only [semantics,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,natural_decode] at hmu
  have hvmu' : (formula .programScale [d.result,(natural W).result]).result.Valid :=
    formula_valid _ _ hvmu
  have hvtau : ∀x∈[(formula .programScale [d.result,(natural W).result]).result,d.result,(natural B).result],x.Valid := by
    simp [hvmu',hd.1,natural_valid]
  have htau := formula_decode .cloneScale _ hvtau
  rw [code,cloneScale_semantics] at htau
  simp only [semantics,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,natural_decode] at htau
  have hdd : d.result.decode=Q4.Candidate.ComputedGeometry.macroSpacing (Q4.Candidate.ComputedGeometry.macros n q D) := by
    simpa [d,ms,macros_decode,Q4.Candidate.ComputedGeometry.macroSpacing] using spacing_decode ms.result (macros_valid _ _)
  refine ⟨macros_decode n q D,hdd,?_,?_⟩
  · change (formula .programScale [d.result,(natural W).result]).result.decode=_
    rw [hmu,hdd]
    rfl
  · change (formula .cloneScale [(formula .programScale [d.result,(natural W).result]).result,d.result,(natural B).result]).result.decode=_
    rw [htau,hmu,hdd]
    rfl

def scaleInput (S D W B : ℕ) : ℕ := 2*meshWidth (S+D)+W+B+3
def muWidth (S D W B : ℕ) : ℕ := 2048*(scaleInput S D W B+1)
def scaleWidth (S D W B : ℕ) : ℕ := 2048*(muWidth S D W B+1)
def scalesBudget (S D W B : ℕ) : ℕ := meshBudget S D+
  spacingBudget (2*S+D) (meshWidth (S+D))+33*(W+1)^2+33*(B+1)^2+
  22000000*(scaleWidth S D W B+4)^2+10

theorem scales_resources (S D W B : ℕ) :
    (scales S D W B).result.delta.Valid ∧ (scales S D W B).result.mu.Valid ∧ (scales S D W B).result.tau.Valid ∧
    (scales S D W B).result.delta.width≤scaleWidth S D W B ∧
    (scales S D W B).result.mu.width≤scaleWidth S D W B ∧
    (scales S D W B).result.tau.width≤scaleWidth S D W B ∧
    (scales S D W B).steps≤scalesBudget S D W B := by
  let ms := macros S D
  let d := spacing ms.result
  let mu := formula .programScale [d.result,(natural W).result]
  let tau := formula .cloneScale [mu.result,d.result,(natural B).result]
  have hd := spacing_resources ms.result (meshWidth (S+D)) (by dsimp [meshWidth]; omega)
    (macros_valid _ _) (macros_width _ _)
  have hw := natural_width W
  have hb := natural_width B
  change d.result.Valid ∧ d.result.width≤2*meshWidth (_+D)+1 ∧
    d.steps≤spacingBudget ms.result.length (meshWidth (_+D)) at hd
  have hvmu : ∀x∈[d.result,(natural W).result],x.Valid := by simp [hd.1,natural_valid]
  have hwmu : ∀x∈[d.result,(natural W).result],x.width≤scaleInput S D W B := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    dsimp [scaleInput]
    omega
  have hm := formula_resources .programScale _ (scaleInput S D W B) (by dsimp [scaleInput]; omega) hvmu hwmu
  change mu.result.Valid ∧ mu.result.width≤muWidth S D W B ∧
    mu.steps≤11000000*([d.result,(natural W).result].length+muWidth S D W B+1)^2 at hm
  have hdmu : d.result.width≤muWidth S D W B := by
    dsimp [muWidth,scaleInput]
    omega
  have hbmu : (natural B).result.width≤muWidth S D W B := by
    dsimp [muWidth,scaleInput]
    omega
  have hvtau : ∀x∈[mu.result,d.result,(natural B).result],x.Valid := by simp [hm.1,hd.1,natural_valid]
  have hwtau : ∀x∈[mu.result,d.result,(natural B).result],x.width≤muWidth S D W B := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨hm.2.1,hdmu,hbmu⟩
  have ht := formula_resources .cloneScale _ (muWidth S D W B) (by dsimp [muWidth]; omega) hvtau hwtau
  change tau.result.Valid ∧ tau.result.width≤scaleWidth S D W B ∧
    tau.steps≤11000000*([mu.result,d.result,(natural B).result].length+scaleWidth S D W B+1)^2 at ht
  have hmw : mu.result.width≤scaleWidth S D W B := by
    have hh := hm.2.1
    change mu.result.width≤muWidth S D W B at hh
    dsimp [scaleWidth]
    omega
  have hdw : d.result.width≤scaleWidth S D W B := by dsimp [scaleWidth]; omega
  change d.result.Valid ∧ mu.result.Valid ∧ tau.result.Valid ∧
    d.result.width≤scaleWidth S D W B ∧ mu.result.width≤scaleWidth S D W B ∧
    tau.result.width≤scaleWidth S D W B ∧ _
  refine ⟨hd.1,hm.1,ht.1,hdw,hmw,ht.2.1,?_⟩
  have hms := macros_steps S D
  change ms.steps≤meshBudget S D at hms
  have hds := hd.2.2
  have hws := natural_steps W
  have hbs := natural_steps B
  have hmus := hm.2.2
  have htaus := ht.2.2
  have hmulim : muWidth S D W B≤scaleWidth S D W B := by dsimp [scaleWidth]; omega
  simp only [List.length_cons,List.length_nil] at hmus htaus
  have hmus' : mu.steps≤11000000*(scaleWidth S D W B+4)^2 := hmus.trans (by
    change 11000000*(2+muWidth S D W B+1)^2≤_
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega)
  have htaus' : tau.steps≤11000000*(scaleWidth S D W B+4)^2 := by
    convert htaus using 1; ring
  rw [show ms.result.length=2*S+D from macros_length S D] at hds
  change ms.steps+d.steps+(natural W).steps+(natural B).steps+mu.steps+tau.steps+10≤_
  dsimp only [scalesBudget]
  omega

#print axioms gapCodesRun_result
#print axioms gapCodesRun_steps
#print axioms minCodeRun_result
#print axioms minCodeRun_steps
#print axioms spacingCodeRun_result
#print axioms spacingCodeRun_steps
#print axioms spacing_decode
#print axioms spacing_resources
#print axioms scales_decode
#print axioms scales_resources
end Q4.Candidate.ConstructionBitGeometry
