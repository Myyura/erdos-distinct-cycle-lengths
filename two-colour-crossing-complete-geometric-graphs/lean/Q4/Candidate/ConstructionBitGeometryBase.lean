import Q4.Candidate.ConstructionBitGeometryScales

/-! Actual indexed original and frame coordinates. Block quotient/remainder,
region tests and index offsets execute Boolean-word division, comparison and
subtraction. The decoded table follows the existing physical vertex order. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.InsertionBit Q4.Candidate.GeometryExpression
open Q4.Candidate.GeometryBitExpressions Q4.Candidate.ConvexSeparation
open Q4.Candidate.RankGap Q4.Candidate.SourceChordGeometry
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramGeometry

def unaryMul (a : ℕ) : ℕ → Run ℕ
  | 0 => ⟨0,1⟩
  | b+1 => let r := unaryMul a b; let s := unaryAdd r.result a
      ⟨s.result,r.steps+s.steps+2⟩

theorem unaryMul_result (a b : ℕ) : (unaryMul a b).result=a*b := by
  induction b with
  | zero => simp [unaryMul]
  | succ b ih => simp [unaryMul,unaryAdd_result,ih,Nat.mul_add]

theorem unaryMul_steps (a b : ℕ) : (unaryMul a b).steps=b*(a+3)+1 := by
  induction b with
  | zero => simp [unaryMul]
  | succ b ih => simp [unaryMul,unaryAdd_steps,ih]; ring

def flatCloneWord (late : Bool) (s w ix : Word) (tau : RawRat) : Run RawRat :=
  let qr := divide ix w
  let a := macroWord late (naturalRaw s) (naturalRaw qr.result.quotient)
  let r := formula .clone [a.result,tau,naturalRaw w,naturalRaw qr.result.remainder]
  ⟨r.result,qr.steps+a.steps+r.steps+12⟩

theorem flatCloneWord_valid (late : Bool) (s w ix : Word) (tau : RawRat) (ht : tau.Valid) :
    (flatCloneWord late s w ix tau).result.Valid := by
  dsimp only [flatCloneWord]
  apply formula_valid
  have ha : (macroWord late (naturalRaw s) (naturalRaw (divide ix w).result.quotient)).result.Valid := by
    apply formula_valid
    simp [start_valid,naturalRaw_valid]
  simp [ha,ht,naturalRaw_valid]

theorem flatCloneWord_decode (late : Bool) (s w ix : Word) (tau : RawRat)
    (ht : tau.Valid) (hw : 0<value w) :
    (flatCloneWord late s w ix tau).result.decode=
      cloneAt ((if late then 5/8 else -3/4)+((value ix/value w:ℕ)+1)/(8*((value s:ℚ)+1)))
        tau.decode (value w) (value ix%value w:ℕ) := by
  let qr := divide ix w
  let a := macroWord late (naturalRaw s) (naturalRaw qr.result.quotient)
  have ha : a.result.Valid := by
    apply formula_valid
    simp [start_valid,naturalRaw_valid]
  have hf := formula_decode .clone [a.result,tau,naturalRaw w,naturalRaw qr.result.remainder]
    (by simp [ha,ht,naturalRaw_valid])
  rw [code,clone_semantics] at hf
  simp only [semantics,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,naturalRaw_decode] at hf
  have hq := divide_quotient_remainder ix w hw
  have ha' := macroWord_decode late (naturalRaw s) (naturalRaw qr.result.quotient)
    (naturalRaw_valid _) (naturalRaw_valid _)
  simp only [naturalRaw_decode] at ha'
  change (formula .clone [a.result,tau,naturalRaw w,naturalRaw qr.result.remainder]).result.decode=_
  rw [hf,ha',hq.1,hq.2]

def selectParameter (s d w ix early middle : Word) (tau : RawRat) : Run RawRat :=
  let c := BinaryWordArithmetic.compare ix early
  if c.result.1 then
    let r := flatCloneWord false s w ix tau
    ⟨r.result,c.steps+r.steps+3⟩
  else
    let e := BinaryWordArithmetic.compare ix middle
    if e.result.1 then
      let off := subtract ix early
      let r := dummyWord (naturalRaw d) (naturalRaw off.result)
      ⟨r.result,c.steps+e.steps+off.steps+r.steps+8⟩
    else
      let off := subtract ix middle
      let r := flatCloneWord true s w off.result tau
      ⟨r.result,c.steps+e.steps+off.steps+r.steps+5⟩

theorem selectParameter_valid (s d w ix early middle : Word) (tau : RawRat) (ht : tau.Valid) :
    (selectParameter s d w ix early middle tau).result.Valid := by
  simp only [selectParameter]
  split_ifs
  · exact flatCloneWord_valid _ _ _ _ _ ht
  · apply formula_valid
    simp [naturalRaw_valid]
  · exact flatCloneWord_valid _ _ _ _ _ ht

theorem selectParameter_decode (s d w ix early middle : Word) (tau : RawRat)
    (ht : tau.Valid) (hw : 0<value w) :
    (selectParameter s d w ix early middle tau).result.decode=
      if value ix<value early then
        cloneAt (-3/4+((value ix/value w:ℕ)+1)/(8*((value s:ℚ)+1))) tau.decode (value w) (value ix%value w:ℕ)
      else if value ix<value middle then
        -1/4+((value ix-value early:ℕ)+1)/(2*((value d:ℚ)+1))
      else cloneAt (5/8+(((value ix-value middle)/value w:ℕ)+1)/(8*((value s:ℚ)+1)))
        tau.decode (value w) ((value ix-value middle)%value w:ℕ) := by
  have hc := (compare_correct ix early).1
  have he := (compare_correct ix middle).1
  simp only [selectParameter,hc,he]
  split_ifs with h1 h2
  · exact flatCloneWord_decode false s w ix tau ht hw
  · have hs := subtract_value ix early (by omega)
    have hs' : value (subtract ix early).result=value ix-value early := by omega
    rw [dummyWord_decode _ _ (naturalRaw_valid _) (naturalRaw_valid _)]
    simp only [naturalRaw_decode,hs']
  · have hs := subtract_value ix middle (by omega)
    have hs' : value (subtract ix middle).result=value ix-value middle := by omega
    rw [flatCloneWord_decode _ _ _ _ _ ht hw]
    simp only [hs',ite_true]

def parameter (S D W : ℕ) (tau : RawRat) (i : ℕ) : Run RawRat :=
  let early := unaryMul S W
  let middle := unaryAdd early.result D
  let s := unaryWord S
  let d := unaryWord D
  let w := unaryWord W
  let ix := unaryWord i
  let ew := unaryWord early.result
  let mw := unaryWord middle.result
  let r := selectParameter s.result d.result w.result ix.result ew.result mw.result tau
  ⟨r.result,early.steps+middle.steps+s.steps+d.steps+w.steps+ix.steps+ew.steps+mw.steps+r.steps+10⟩

theorem parameter_valid (S D W : ℕ) (tau : RawRat) (i : ℕ) (ht : tau.Valid) :
    (parameter S D W tau i).result.Valid := selectParameter_valid _ _ _ _ _ _ _ ht

theorem parameter_decode (n q D W B : ℕ) (tau : RawRat) (ht : tau.Valid)
    (hW : 0<W) (htau : tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros n q D) W B)
    (i : Fin (O n q D W)) :
    (parameter (n*q) D W tau i.val).result.decode=Q4.Candidate.ComputedGeometry.parameter n q D W B i := by
  simp only [parameter,unaryMul_result,unaryAdd_result]
  rw [selectParameter_decode _ _ _ _ _ _ _ ht (by simpa [unaryWord_value] using hW)]
  simp only [unaryWord_value,htau,Q4.Candidate.ComputedGeometry.parameter,
    Q4.Candidate.OriginalVertexLayout.flatClone,macroParameter]
  split_ifs <;> rfl

def originalPoint (S D W : ℕ) (tau : RawRat) (i : ℕ) : Run RawPoint :=
  let y := parameter S D W tau i
  let x := formula .originalX [y.result]
  ⟨(x.result,y.result),y.steps+x.steps+4⟩

theorem originalPoint_valid (S D W : ℕ) (tau : RawRat) (i : ℕ) (ht : tau.Valid) :
    (originalPoint S D W tau i).result.Valid := by
  have hy := parameter_valid S D W tau i ht
  exact ⟨formula_valid _ _ (by simp [hy]),hy⟩

theorem originalPoint_decode (n q D W B : ℕ) (tau : RawRat) (ht : tau.Valid)
    (hW : 0<W) (htau : tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros n q D) W B)
    (i : Fin (O n q D W)) :
    (originalPoint (n*q) D W tau i.val).result.decode=original (Q4.Candidate.ComputedGeometry.parameter n q D W B i) := by
  have hy := parameter_decode n q D W B tau ht hW htau i
  have hx := formula_decode .originalX [(parameter (n*q) D W tau i.val).result]
    (by simp [parameter_valid _ _ _ _ _ ht])
  rw [code,originalX_semantics] at hx
  simp only [semantics,List.getElem?_cons_zero,Option.getD_some] at hx
  apply Prod.ext
  · exact hx.trans (by rw [hy])
  · exact hy

def framePoint (B : ℕ) (i : ℕ) : Run RawPoint :=
  let b := natural B
  let k := natural i
  let y := formula .frameParameter [k.result,b.result]
  let x := formula .frameX [y.result]
  ⟨(x.result,y.result),b.steps+k.steps+y.steps+x.steps+6⟩

theorem framePoint_valid (B i : ℕ) : (framePoint B i).result.Valid := by
  have hy : (formula .frameParameter [(natural i).result,(natural B).result]).result.Valid :=
    formula_valid _ _ (by simp [natural_valid])
  exact ⟨formula_valid _ _ (by simp [hy]),hy⟩

theorem framePoint_decode (B : ℕ) (i : Fin B) :
    (framePoint B i.val).result.decode=frame (Q4.Candidate.DoubleCapGrid.frameParameter B i) := by
  have hy := formula_decode .frameParameter [(natural i.val).result,(natural B).result]
    (by simp [natural_valid])
  rw [code,frameParameter_semantics] at hy
  simp only [semantics,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,natural_decode] at hy
  have hyv : (formula .frameParameter [(natural i.val).result,(natural B).result]).result.Valid :=
    formula_valid _ _ (by simp [natural_valid])
  have hx := formula_decode .frameX [(formula .frameParameter [(natural i.val).result,(natural B).result]).result]
    (by simp [hyv])
  rw [code,frameX_semantics] at hx
  simp only [semantics,List.getElem?_cons_zero,Option.getD_some] at hx
  apply Prod.ext
  · exact hx.trans (by rw [hy]; rfl)
  · exact hy

def originalCount (S D W : ℕ) : Run ℕ :=
  let sw := unaryMul S W
  let sd := unaryAdd sw.result D
  let total := unaryAdd sd.result sw.result
  ⟨total.result,sw.steps+sd.steps+total.steps+3⟩

theorem originalCount_result (S D W : ℕ) : (originalCount S D W).result=S*W+D+S*W := by
  simp [originalCount,unaryMul_result,unaryAdd_result]

def base (S D W B : ℕ) (tau : RawRat) : Run (List RawPoint) :=
  let count := originalCount S D W
  let oi := finRangeRun count.result
  let bi := finRangeRun B
  let os := mapRun (fun i => originalPoint S D W tau i.val) oi.result
  let bs := mapRun (fun i => framePoint B i.val) bi.result
  let out := appendRun os.result bs.result
  ⟨out.result,count.steps+oi.steps+bi.steps+os.steps+bs.steps+out.steps+6⟩

theorem base_result (S D W B : ℕ) (tau : RawRat) :
    (base S D W B tau).result=
      (List.finRange (S*W+D+S*W)).map (fun i => (originalPoint S D W tau i.val).result)++
      (List.finRange B).map (fun i => (framePoint B i.val).result) := by
  simp only [base,appendRun_result,mapRun_result,finRangeRun_result]
  exact congrArg (fun k => (List.finRange k).map (fun i => (originalPoint S D W tau i.val).result)++
    (List.finRange B).map (fun i => (framePoint B i.val).result)) (originalCount_result S D W)

theorem base_length (S D W B : ℕ) (tau : RawRat) : (base S D W B tau).result.length=S*W+D+S*W+B := by
  simp [base_result]

theorem base_valid (S D W B : ℕ) (tau : RawRat) (ht : tau.Valid) :
    ∀p∈(base S D W B tau).result,p.Valid := by
  intro p hp
  simp only [base_result,List.mem_append,List.mem_map] at hp
  rcases hp with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · exact originalPoint_valid _ _ _ _ _ ht
  · exact framePoint_valid _ _

theorem base_decode (n q D W B : ℕ) (tau : RawRat) (ht : tau.Valid) (hW : 0<W)
    (htau : tau.decode=Q4.Candidate.ComputedGeometry.cloneScale (Q4.Candidate.ComputedGeometry.macros n q D) W B) :
    ((base (n*q) D W B tau).result.map RawPoint.decode).toFinset=Q4.Candidate.ComputedGeometry.fixedBase n q D W B := by
  simp only [base_result,List.map_append,List.map_map,Function.comp_def]
  have hpoint (i : Fin (n*q*W+D+n*q*W)) := originalPoint_decode n q D W B tau ht hW htau i
  simp only [hpoint,framePoint_decode,List.toFinset_append,Q4.Candidate.ComputedGeometry.fixedBase,
    Q4.Candidate.DoubleCapGrid.basePoints,Q4.Candidate.ComputedGeometry.originalParameters,
    Q4.Candidate.OriginalVertexLayout.frameParameters]
  congr 1 <;> ext p <;> simp

#print axioms unaryMul_result
#print axioms unaryMul_steps
#print axioms flatCloneWord_valid
#print axioms flatCloneWord_decode
#print axioms selectParameter_valid
#print axioms selectParameter_decode
#print axioms parameter_valid
#print axioms parameter_decode
#print axioms originalPoint_valid
#print axioms originalPoint_decode
#print axioms framePoint_valid
#print axioms framePoint_decode
#print axioms originalCount_result
#print axioms base_result
#print axioms base_length
#print axioms base_valid
#print axioms base_decode
end Q4.Candidate.ConstructionBitGeometry
