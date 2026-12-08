import Q4.Candidate.ConstructionBitBaselineGeometry
import Q4.Candidate.ConstructionBitBaselineThreshold

/-! The canonical colours are evaluated from their fixed rational expression,
with unary indices converted by actual repeated word addition. No native
rational comparison is an executable leaf. -/
namespace Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProposedPalette
open Q4.Candidate.RawRatExpression
open scoped BigOperators

def unaryRaw (n : ℕ) : Run RawRat :=
  let z := natRun n
  let r := ConstructionBitBaselineThreshold.integerRaw z.result
  ⟨r.result,z.steps+r.steps+1⟩
theorem unaryRaw_valid (n : ℕ) : (unaryRaw n).result.Valid :=
  ConstructionBitBaselineThreshold.integerRaw_valid _
@[simp] theorem unaryRaw_decode (n : ℕ) : (unaryRaw n).result.decode=(n:ℚ) := by
  simp [unaryRaw,ConstructionBitBaselineThreshold.integerRaw_decode]
theorem unaryRaw_width (n : ℕ) : (unaryRaw n).result.width≤3*n+1 := by
  have h := sumInt_width n 1 (fun _ => oneRun) (fun _ => by decide)
  have hh := ConstructionBitBaselineThreshold.integerRaw_width (natRun n).result
  dsimp only [unaryRaw]
  exact hh.trans (max_le (by simpa [natRun] using h.trans (by omega)) (by omega))
theorem unaryRaw_steps (n : ℕ) : (unaryRaw n).steps≤1000*(n+1)^2 := by
  have h := sumInt_steps n 1 1 (fun _ => oneRun) (fun _ => by decide) (fun _ => by decide)
  have w := sumInt_width n 1 (fun _ => oneRun) (fun _ => by decide)
  have hh := ConstructionBitBaselineThreshold.integerRaw_steps (natRun n).result
  change (natRun n).steps≤_ at h
  change (natRun n).result.width≤_ at w
  dsimp only [unaryRaw]
  nlinarith

def halfCode : Expr := .app .div .one (.app .add .one .one)
def canonicalCode : Expr := .app .add
  (.app .div (.app .add (.input 0) halfCode) (.input 1))
  (.app .div (.app .add (.input 2) halfCode) (.input 3))

def canonicalRun {B O : ℕ} (x : Fin B×Fin O) : Run Bool :=
  let b := unaryRaw x.1.val
  let bn := unaryRaw B
  let o := unaryRaw x.2.val
  let on := unaryRaw O
  let r := eval [b.result,bn.result,o.result,on.result] canonicalCode
  let c := rawCompare r.result rawOne
  ⟨c.result.1,b.steps+bn.steps+o.steps+on.steps+r.steps+c.steps+7⟩

theorem canonicalRun_correct {B O : ℕ} (x : Fin B×Fin O) :
    (canonicalRun x).result=ComputedBackground.canonical x := by
  have hv : ∀r∈[(unaryRaw x.1.val).result,(unaryRaw B).result,
      (unaryRaw x.2.val).result,(unaryRaw O).result],r.Valid := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨unaryRaw_valid _,unaryRaw_valid _,unaryRaw_valid _,unaryRaw_valid _⟩
  have he := eval_correct _ hv canonicalCode
  have hc := (rawCompare_correct (eval _ canonicalCode).result rawOne
    (eval_valid _ hv canonicalCode) rawOne_valid).1
  apply Bool.eq_iff_iff.mpr
  dsimp only [canonicalRun,ComputedBackground.canonical]
  rw [decide_eq_true_eq,hc,he,rawOne_decode]
  norm_num [canonicalCode,halfCode,semantics,Op.eval]

def canonicalBudget (N : ℕ) : ℕ := 10000000*(N+2)^4

theorem canonicalRun_steps {B O : ℕ} (x : Fin B×Fin O) (N : ℕ)
    (hB : B≤N) (hO : O≤N) : (canonicalRun x).steps≤canonicalBudget N := by
  let xs := [(unaryRaw x.1.val).result,(unaryRaw B).result,
    (unaryRaw x.2.val).result,(unaryRaw O).result]
  have hv : ∀r∈xs,r.Valid := by
    simp only [xs,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨unaryRaw_valid _,unaryRaw_valid _,unaryRaw_valid _,unaryRaw_valid _⟩
  have hw : ∀r∈xs,r.width≤3*N+1 := by
    simp only [xs,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨(unaryRaw_width _).trans (by omega),(unaryRaw_width _).trans (by omega),
      (unaryRaw_width _).trans (by omega),(unaryRaw_width _).trans (by omega)⟩
  have hrw := eval_width xs (3*N+1) (by omega) hv hw canonicalCode
  have hrt := eval_steps xs (3*N+1) (by omega) hv hw canonicalCode
  have hc := rawCompare_steps (eval xs canonicalCode).result rawOne
  have hbudget : budget (3*N+1) canonicalCode=12*N+15 := by
    simp only [canonicalCode,halfCode,budget,Op.budget]
    omega
  have hnodes : nodes canonicalCode=19 := rfl
  rw [hbudget] at hrw hrt
  rw [hnodes] at hrt
  have hlen : xs.length=4 := rfl
  rw [hlen] at hrt
  rw [rawOne_width] at hc
  have hc' : (rawCompare (eval xs canonicalCode).result rawOne).steps≤1000*(12*N+17)^2 :=
    hc.trans (by apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega)
  have h0 := unaryRaw_steps x.1.val
  have h1 := unaryRaw_steps B
  have h2 := unaryRaw_steps x.2.val
  have h3 := unaryRaw_steps O
  have h0' : (unaryRaw x.1.val).steps≤1000*(N+1)^2 := h0.trans (by gcongr; exact x.1.isLt.le.trans hB)
  have h1' : (unaryRaw B).steps≤1000*(N+1)^2 := h1.trans (by gcongr)
  have h2' : (unaryRaw x.2.val).steps≤1000*(N+1)^2 := h2.trans (by gcongr; exact x.2.isLt.le.trans hO)
  have h3' : (unaryRaw O).steps≤1000*(N+1)^2 := h3.trans (by gcongr)
  dsimp only [canonicalRun,canonicalBudget]
  change _ ≤ 10000000*(N+2)^4
  dsimp only [xs] at hc' hrt
  nlinarith [sq_nonneg (N*N)]

def spinWord (b : Bool) : SignedWord := if b then signedOne else negWord signedOne
@[simp] theorem spinWord_decode (b : Bool) : (spinWord b).decode=Q4.JointProbe.spin b := by
  cases b <;> rfl
theorem spinWord_width (b : Bool) : (spinWord b).width=1 := by cases b <;> rfl

/-- Reusable field of an arbitrary explicit segment against the complete
canonical frame/original grid. Both endpoint reads occur inside the scan. -/
def pointFieldRun (s : PointStore) (B O : ℕ) (a b : RawPoint) : Run SignedWord :=
  pairSum B O (fun x =>
    let c := pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl x.1))
    let d := pointRead (O:=O) (B:=B) (P:=0) s (.inl x.2)
    let g := properCross a b c.result d.result
    let k := canonicalRun x
    ⟨if g.result then spinWord k.result else signedZero,c.steps+d.steps+g.steps+k.steps+5⟩)

theorem pointFieldRun_decode (s : PointStore) (B O : ℕ) (a b : RawPoint)
    (ha : a.Valid) (hb : b.Valid) (hv : s.Valid (O:=O) (B:=B) (P:=0)) :
    (pointFieldRun s B O a b).result.decode=
      ∑x : Fin B×Fin O,if ProperCross a.decode b.decode
        (pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl x.1))).result.decode
        (pointRead (O:=O) (B:=B) (P:=0) s (.inl x.2)).result.decode
      then Q4.JointProbe.spin (ComputedBackground.canonical x) else 0 := by
  rw [pointFieldRun,pairSum_decode]
  apply Finset.sum_congr rfl
  intro x _
  have h := properCross_correct a b
    (pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl x.1))).result
    (pointRead (O:=O) (B:=B) (P:=0) s (.inl x.2)).result ha hb (hv _) (hv _)
  simp only [h,canonicalRun_correct]
  split_ifs <;> simp [spinWord_decode,signedZero_decode]

def palettePair {S : ℕ} : Site S→Site S→Run (Bool×Bool)
  | .early i,.early j =>
    let c := unaryCompare i.val j.val
    ⟨(!c.result.2,false),c.steps+2⟩
  | .late i,.late j =>
    let c := unaryCompare i.val j.val
    ⟨(!c.result.2,true),c.steps+2⟩
  | .early i,.late j =>
    let c := unaryCompare i.val j.val
    ⟨(!c.result.2,c.result.1),c.steps+2⟩
  | .late j,.early i =>
    let c := unaryCompare i.val j.val
    ⟨(!c.result.2,c.result.1),c.steps+2⟩
  | .dummy,.dummy => ⟨(false,false),1⟩
  | .late _,.dummy | .dummy,.late _ => ⟨(true,true),1⟩
  | _,_ => ⟨(true,false),1⟩

theorem unaryCompare_result (i j : ℕ) :
    (unaryCompare i j).result=(decide (i<j),decide (i=j)) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (unaryCompare_correct i j).1
  · apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (unaryCompare_correct i j).2

theorem palettePair_correct {S : ℕ} (u v : Site S) :
    (palettePair u v).result=(decide (allowed u v),color u v) := by
  cases u <;> cases v <;>
    simp [palettePair,unaryCompare_result,allowed,color,Fin.ext_iff]
  all_goals first | rfl | exact eq_comm

theorem palettePair_steps {S : ℕ} (u v : Site S) :
    (palettePair u v).steps≤2*S+3 := by
  cases u with
  | dummy => cases v <;> simp [palettePair]
  | early i =>
    cases v with
    | dummy => simp [palettePair]
    | early j => have h := unaryCompare_steps i.val j.val; have hi := i.isLt; have hj := j.isLt; dsimp [palettePair]; omega
    | late j => have h := unaryCompare_steps i.val j.val; have hi := i.isLt; have hj := j.isLt; dsimp [palettePair]; omega
  | late i =>
    cases v with
    | dummy => simp [palettePair]
    | early j => have h := unaryCompare_steps j.val i.val; have hi := i.isLt; have hj := j.isLt; dsimp [palettePair]; omega
    | late j => have h := unaryCompare_steps i.val j.val; have hi := i.isLt; have hj := j.isLt; dsimp [palettePair]; omega

def paletteRead {O S : ℕ} (sites : List (Site S)) (e : Inner O) : Run (Bool×Bool) :=
  let a := readList .dummy sites e.val.1.val
  let b := readList .dummy sites e.val.2.val
  let r := palettePair a.result b.result
  ⟨r.result,a.steps+b.steps+r.steps+3⟩

def SitesRealize {O S : ℕ} (sites : List (Site S)) (site : Fin O→Site S) : Prop :=
  ∀i,(readList .dummy sites i.val).result=site i

theorem paletteRead_correct {O S : ℕ} (sites : List (Site S)) (site : Fin O→Site S)
    (hs : SitesRealize sites site) (e : Inner O) :
    (paletteRead sites e).result=(ComputedCore.chosen site e,paletteBit site e) := by
  dsimp only [SitesRealize] at hs
  simp only [paletteRead,palettePair_correct,hs,ComputedCore.chosen,paletteBit]

theorem paletteRead_steps {O S : ℕ} (sites : List (Site S)) (e : Inner O) :
    (paletteRead sites e).steps≤2*sites.length+2*S+8 := by
  have ha := readList_steps Site.dummy sites e.val.1.val
  have hb := readList_steps Site.dummy sites e.val.2.val
  have hr := palettePair_steps (readList Site.dummy sites e.val.1.val).result
    (readList Site.dummy sites e.val.2.val).result
  dsimp only [paletteRead]
  omega

end Q4.Candidate.ConstructionBitBaseline

#print axioms Q4.Candidate.ConstructionBitBaseline.canonicalRun_correct
#print axioms Q4.Candidate.ConstructionBitBaseline.canonicalRun_steps
#print axioms Q4.Candidate.ConstructionBitBaseline.pointFieldRun_decode
