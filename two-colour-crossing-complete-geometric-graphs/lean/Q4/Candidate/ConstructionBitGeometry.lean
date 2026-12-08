import Q4.Candidate.InsertionBitCandidates
import Q4.Candidate.GeometryBitExpressions
import Q4.Candidate.MacroSpacingBits

/-! Explicit word tables for the geometric macro mesh. Constants are literal
binary rationals; all generated coordinates execute closed expression code.
Unary enumeration, word conversion, table traversal and append are charged. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.InsertionBit Q4.Candidate.GeometryExpression
open Q4.Candidate.GeometryBitExpressions Q4.Candidate.MacroSpacingBits
open Q4.Candidate.ConvexSeparation Q4.Candidate.SourceChordGeometry

def start (late : Bool) : RawRat :=
  if late then ⟨false,[true,false,true],[false,false,false,true]⟩
  else ⟨true,[true,true],[false,false,true]⟩

theorem start_valid (late : Bool) : (start late).Valid := by
  cases late <;> norm_num [start,RawRat.Valid,value,bit]

theorem start_decode (late : Bool) : (start late).decode=if late then 5/8 else -3/4 := by
  cases late <;> norm_num [start,RawRat.decode,RawRat.num,value,bit]

theorem start_width (late : Bool) : (start late).width≤4 := by cases late <;> decide

def natural (n : ℕ) : Run RawRat :=
  let w := unaryWord n
  ⟨naturalRaw w.result,w.steps+3⟩

theorem natural_decode (n : ℕ) : (natural n).result.decode=(n:ℚ) := by
  simp [natural,naturalRaw_decode,unaryWord_value]

theorem natural_valid (n : ℕ) : (natural n).result.Valid := naturalRaw_valid _

theorem natural_width (n : ℕ) : (natural n).result.width≤n+1 := by
  change max (unaryWord n).result.length 1≤n+1
  exact max_le (unaryWord_length n) (by omega)

theorem natural_steps (n : ℕ) : (natural n).steps≤33*(n+1)^2 := by
  have h := unaryWord_steps n
  simp only [natural]
  nlinarith [Nat.zero_le n]

/-- Packing and traversing the finite register list is charged explicitly. -/
def formula (f : Formula) (xs : List RawRat) : Run RawRat :=
  let r := eval xs (code f)
  ⟨r.result,r.steps+2*xs.length+3⟩

theorem formula_decode (f : Formula) (xs : List RawRat) (hv : ∀x∈xs,x.Valid) :
    (formula f xs).result.decode=semantics xs (code f) := eval_correct xs hv _

theorem formula_valid (f : Formula) (xs : List RawRat) (hv : ∀x∈xs,x.Valid) :
    (formula f xs).result.Valid := by
  dsimp only [formula]
  exact eval_valid xs hv _

theorem formula_resources (f : Formula) (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) :
    (formula f xs).result.Valid ∧ (formula f xs).result.width≤2048*(L+1) ∧
    (formula f xs).steps≤11000000*(xs.length+2048*(L+1)+1)^2 := by
  have h := GeometryBitExpressions.formula_resources xs L hL hv hw f
  refine ⟨h.1,h.2.1,?_⟩
  simp only [formula]
  nlinarith [h.2.2.1]

def macroWord (late : Bool) (s i : RawRat) : Run RawRat :=
  formula .macro [start late,i,s]

theorem macroWord_decode (late : Bool) (s i : RawRat) (hs : s.Valid) (hi : i.Valid) :
    (macroWord late s i).result.decode=(if late then 5/8 else -3/4)+(i.decode+1)/(8*(s.decode+1)) := by
  rw [macroWord,formula_decode _ _ (by simp [start_valid,hs,hi]),code,macro_semantics]
  simp [semantics,start_decode]

def dummyWord (d i : RawRat) : Run RawRat := formula .dummy [i,d]

theorem dummyWord_decode (d i : RawRat) (hd : d.Valid) (hi : i.Valid) :
    (dummyWord d i).result.decode= -1/4+(i.decode+1)/(2*(d.decode+1)) := by
  rw [dummyWord,formula_decode _ _ (by simp [hd,hi]),code,dummy_semantics]
  simp [semantics]

def macroAt (S : ℕ) (late : Bool) (i : Fin S) : Run RawRat :=
  let s := natural S
  let k := natural i.val
  let r := macroWord late s.result k.result
  ⟨r.result,s.steps+k.steps+r.steps+3⟩

def dummyAt (D : ℕ) (i : Fin D) : Run RawRat :=
  let d := natural D
  let k := natural i.val
  let r := dummyWord d.result k.result
  ⟨r.result,d.steps+k.steps+r.steps+3⟩

theorem macroAt_decode (n q : ℕ) (late : Bool) (i : Fin (n*q)) :
    (macroAt (n*q) late i).result.decode=macroParameter n q (if late then 5/8 else -3/4) i.val := by
  simp only [macroAt,macroWord_decode late _ _ (natural_valid _) (natural_valid _),natural_decode,macroParameter]

theorem dummyAt_decode (D : ℕ) (i : Fin D) :
    (dummyAt D i).result.decode=Q4.Candidate.MacroLayout.dummyParameter D i := by
  simp [dummyAt,dummyWord_decode _ _ (natural_valid _) (natural_valid _),natural_decode,
    Q4.Candidate.MacroLayout.dummyParameter]

def meshWidth (T : ℕ) : ℕ := 2048*(T+6)
def meshCost (T : ℕ) : ℕ := 20000000*(2048*(T+6)+5)^2

theorem macroAt_resources (S T : ℕ) (late : Bool) (i : Fin S) (hS : S≤T) :
    (macroAt S late i).result.Valid ∧ (macroAt S late i).result.width≤meshWidth T ∧
    (macroAt S late i).steps≤meshCost T := by
  have hs := natural_width S
  have hi := natural_width i.val
  have hv : ∀x∈[start late,(natural i.val).result,(natural S).result],x.Valid := by
    simp [start_valid,natural_valid]
  have hw : ∀x∈[start late,(natural i.val).result,(natural S).result],x.width≤T+5 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    have hst := start_width late
    omega
  have h := formula_resources .macro _ (T+5) (by omega) hv hw
  have cs := natural_steps S
  have ci := natural_steps i.val
  have cs' : (natural S).steps≤33*(T+1)^2 := cs.trans (by gcongr)
  have ci' : (natural i.val).steps≤33*(T+1)^2 := ci.trans (by gcongr; omega)
  refine ⟨h.1,by simpa only [macroAt,macroWord,meshWidth,Nat.add_assoc,Nat.reduceAdd] using h.2.1,?_⟩
  simp only [List.length_cons,List.length_nil] at h
  simp only [macroAt,macroWord,meshCost]
  nlinarith [h.2.2]

theorem dummyAt_resources (D T : ℕ) (i : Fin D) (hD : D≤T) :
    (dummyAt D i).result.Valid ∧ (dummyAt D i).result.width≤meshWidth T ∧
    (dummyAt D i).steps≤meshCost T := by
  have hd := natural_width D
  have hi := natural_width i.val
  have hv : ∀x∈[(natural i.val).result,(natural D).result],x.Valid := by simp [natural_valid]
  have hw : ∀x∈[(natural i.val).result,(natural D).result],x.width≤T+5 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    omega
  have h := formula_resources .dummy _ (T+5) (by omega) hv hw
  have cd := natural_steps D
  have ci := natural_steps i.val
  have cd' : (natural D).steps≤33*(T+1)^2 := cd.trans (by gcongr)
  have ci' : (natural i.val).steps≤33*(T+1)^2 := ci.trans (by gcongr; omega)
  refine ⟨h.1,by simpa only [dummyAt,dummyWord,meshWidth,Nat.add_assoc,Nat.reduceAdd] using h.2.1,?_⟩
  simp only [List.length_cons,List.length_nil] at h
  simp only [dummyAt,dummyWord,meshCost]
  nlinarith [h.2.2]

def macros (S D : ℕ) : Run (List RawRat) :=
  let si := finRangeRun S
  let di := finRangeRun D
  let early := mapRun (macroAt S false) si.result
  let late := mapRun (macroAt S true) si.result
  let dummy := mapRun (dummyAt D) di.result
  let el := appendRun early.result late.result
  let all := appendRun el.result dummy.result
  ⟨all.result,si.steps+di.steps+early.steps+late.steps+dummy.steps+el.steps+all.steps+7⟩

theorem macros_result (S D : ℕ) :
    (macros S D).result=(List.finRange S).map (fun i => (macroAt S false i).result)++
      (List.finRange S).map (fun i => (macroAt S true i).result)++
      (List.finRange D).map (fun i => (dummyAt D i).result) := by
  simp [macros,appendRun_result,mapRun_result,finRangeRun_result]

theorem macros_length (S D : ℕ) : (macros S D).result.length=2*S+D := by
  simp [macros_result]
  omega

theorem macros_decode (n q D : ℕ) :
    ((macros (n*q) D).result.map RawRat.decode).toFinset=Q4.Candidate.ComputedGeometry.macros n q D := by
  simp only [macros_result,List.map_append,List.map_map,Function.comp_def,macroAt_decode,dummyAt_decode,
    Bool.false_eq_true,ite_false,ite_true,List.toFinset_append,Q4.Candidate.ComputedGeometry.macros]
  congr 2

theorem macros_valid (S D : ℕ) : ∀x∈(macros S D).result,x.Valid := by
  intro x hx
  simp only [macros_result,List.mem_append,List.mem_map] at hx
  rcases hx with (⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · exact (macroAt_resources S (S+D) false i (by omega)).1
  · exact (macroAt_resources S (S+D) true i (by omega)).1
  · exact (dummyAt_resources D (S+D) i (by omega)).1

theorem macros_width (S D : ℕ) : ∀x∈(macros S D).result,x.width≤meshWidth (S+D) := by
  intro x hx
  simp only [macros_result,List.mem_append,List.mem_map] at hx
  rcases hx with (⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · exact (macroAt_resources S (S+D) false i (by omega)).2.1
  · exact (macroAt_resources S (S+D) true i (by omega)).2.1
  · exact (dummyAt_resources D (S+D) i (by omega)).2.1

def meshBudget (S D : ℕ) : ℕ := (2*S+D+1)*(meshCost (S+D)+20)+6*(S+D+1)^2

theorem macros_steps (S D : ℕ) : (macros S D).steps≤meshBudget S D := by
  have hs := finRangeRun_steps S
  have hd := finRangeRun_steps D
  have he := mapRun_steps (macroAt S false) (finRangeRun S).result (meshCost (S+D))
    (fun i _ => (macroAt_resources S (S+D) false i (by omega)).2.2)
  have hl := mapRun_steps (macroAt S true) (finRangeRun S).result (meshCost (S+D))
    (fun i _ => (macroAt_resources S (S+D) true i (by omega)).2.2)
  have hdd := mapRun_steps (dummyAt D) (finRangeRun D).result (meshCost (S+D))
    (fun i _ => (dummyAt_resources D (S+D) i (by omega)).2.2)
  rw [show (finRangeRun S).result.length=S by simp [finRangeRun_result]] at he hl
  rw [show (finRangeRun D).result.length=D by simp [finRangeRun_result]] at hdd
  simp only [macros,appendRun_steps,appendRun_result,List.length_append,mapRun_result,List.length_map,
    finRangeRun_result,List.length_finRange,meshBudget]
  rw [finRangeRun_result] at he hl hdd
  nlinarith

#print axioms start_valid
#print axioms start_decode
#print axioms start_width
#print axioms natural_decode
#print axioms natural_valid
#print axioms natural_width
#print axioms natural_steps
#print axioms formula_decode
#print axioms formula_valid
#print axioms formula_resources
#print axioms macroWord_decode
#print axioms dummyWord_decode
#print axioms macroAt_decode
#print axioms dummyAt_decode
#print axioms macroAt_resources
#print axioms dummyAt_resources
#print axioms macros_result
#print axioms macros_length
#print axioms macros_decode
#print axioms macros_valid
#print axioms macros_width
#print axioms macros_steps
end Q4.Candidate.ConstructionBitGeometry
