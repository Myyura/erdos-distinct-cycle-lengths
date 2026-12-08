import Q4.Candidate.ConstructionBitBaselineColors
import Q4.Candidate.InsertionBitCandidates

/-! A materialized fan-colour table. Its construction traversals and later
row/cell reads are included in the execution count. -/
namespace Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation
open scoped BigOperators

def fieldRun {O B P : ℕ} (s : PointStore) (e : Edge O B P) : Run SignedWord :=
  pairSum B O (fun x =>
    let c := crossRead s e (.inl x)
    let k := canonicalRun x
    ⟨if c.result then spinWord k.result else signedZero,c.steps+k.steps+3⟩)

theorem fieldRun_decode {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (e : Edge O B P) :
    (fieldRun s e).result.decode=ComputedBackground.field ys ts rs e := by
  rw [fieldRun,pairSum_decode,ComputedBackground.field]
  apply Finset.sum_congr rfl
  intro x _
  have h := crossRead_correct s ys ts rs hv hr e (.inl x)
  simp only [h,canonicalRun_correct]
  split_ifs <;> simp [spinWord_decode,signedZero_decode]

def fieldBudget (N L : ℕ) : ℕ :=
  loopBudget N (loopBudget N (4*N+crossingBudget L+canonicalBudget N+15))

theorem fieldRun_resources {O B P : ℕ} (s : PointStore) (e : Edge O B P)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    Bounded (fieldRun s e) (fieldBudget N L) := by
  apply pairSum_bounded B O N _ hB hO
  intro x
  have hc := crossRead_steps s e (.inl x) L hL hv hw
  have hk := canonicalRun_steps x N hB hO
  dsimp only [Bounded]
  constructor
  · split_ifs
    · rw [spinWord_width]; omega
    · change 0≤_; omega
  · omega

theorem pointFieldRun_resources (s : PointStore) (B O : ℕ) (a b : RawPoint)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (ha : a.Valid) (hb : b.Valid) (wa : a.width≤L) (wb : b.width≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L) :
    Bounded (pointFieldRun s B O a b) (fieldBudget N L) := by
  apply pairSum_bounded B O N _ hB hO
  intro x
  have hc := pointRead_steps s (Sum.inr (Sum.inl x.1) : Vertex O B 0)
  have hd := pointRead_steps s (Sum.inl x.2 : Vertex O B 0)
  have hg := properCross_steps a b
    (pointRead (O:=O) (B:=B) (P:=0) s (.inr (.inl x.1))).result
    (pointRead (O:=O) (B:=B) (P:=0) s (.inl x.2)).result
    L hL ha hb (hv _) (hv _) wa wb (hw _) (hw _)
  have hk := canonicalRun_steps x N hB hO
  dsimp only [Bounded]
  constructor
  · split_ifs
    · rw [spinWord_width]; omega
    · change 0≤_; omega
  · omega

def fanRun {O B P : ℕ} (s : PointStore) (t : Fin B×Fin P) : Run Bool :=
  let f := fieldRun (O:=O) s (T t)
  let c := signedCompare f.result signedZero
  ⟨c.result.1,f.steps+c.steps+2⟩

theorem fanRun_correct {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (t : Fin B×Fin P) :
    (fanRun (O:=O) s t).result=ComputedBackground.fans ys ts rs t := by
  apply Bool.eq_iff_iff.mpr
  have hc := (signedCompare_correct (fieldRun (O:=O) s (T t)).result signedZero).1
  simpa only [fanRun,ComputedBackground.fans,decide_eq_true_eq,
    fieldRun_decode s ys ts rs hv hr,signedZero_decode] using hc

def fanBudget (N L : ℕ) : ℕ := 100*(fieldBudget N L+1)
theorem fanRun_steps {O B P : ℕ} (s : PointStore) (t : Fin B×Fin P)
    (N L : ℕ) (hB : B≤N) (hO : O≤N) (hs : s.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    (fanRun (O:=O) s t).steps≤fanBudget N L := by
  have hf := fieldRun_resources s (T t) N L hB hO hs hL hv hw
  have hc := signedCompare_steps (fieldRun (O:=O) s (T t)).result signedZero
  have hz : signedZero.width=0 := rfl
  rw [hz] at hc
  dsimp only [fanRun,fanBudget]
  nlinarith [hf.1,hf.2]

def fanTable {O B P : ℕ} (s : PointStore) : Run (List (List Bool)) :=
  let bs := finRangeRun B
  let ps := finRangeRun P
  let r := mapList (fun b : Fin B => mapList (fun p : Fin P => fanRun (O:=O) s (b,p))
    ps.result) bs.result
  ⟨r.result,r.steps+bs.steps+ps.steps+3⟩

def fanRead {B P : ℕ} (cache : List (List Bool)) (t : Fin B×Fin P) : Run Bool :=
  let r := readList [] cache t.1.val
  let c := readList false r.result t.2.val
  ⟨c.result,r.steps+c.steps+1⟩

theorem fanRead_correct {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (t : Fin B×Fin P) :
    (fanRead (fanTable (O:=O) (B:=B) (P:=P) s).result t).result=ComputedBackground.fans ys ts rs t := by
  simp [fanRead,fanTable,finRangeRun_result,mapList_result,readList_result,
    fanRun_correct s ys ts rs hv hr,t.1.isLt,t.2.isLt]

theorem fanRead_steps {O B P : ℕ} (s : PointStore) (t : Fin B×Fin P) :
    (fanRead (fanTable (O:=O) (B:=B) (P:=P) s).result t).steps≤B+P+3 := by
  have hrow := readList_steps ([] : List Bool) (fanTable (O:=O) (B:=B) (P:=P) s).result t.1.val
  have hcell := readList_steps false
    (readList [] (fanTable (O:=O) (B:=B) (P:=P) s).result t.1.val).result t.2.val
  have hlen : (fanTable (O:=O) (B:=B) (P:=P) s).result.length=B := by simp [fanTable,finRangeRun_result]
  have hcelllen : (readList [] (fanTable (O:=O) (B:=B) (P:=P) s).result t.1.val).result.length=P := by
    simp [fanTable,finRangeRun_result,t.1.isLt]
  rw [hlen] at hrow
  rw [hcelllen] at hcell
  dsimp only [fanRead]
  omega

def fanTableBudget (N L : ℕ) : ℕ := (N+1)^2*(fanBudget N L+10)
theorem fanTable_steps {O B P : ℕ} (s : PointStore) (N L : ℕ)
    (hB : B≤N) (hO : O≤N) (hP : P≤N) (hs : s.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    (fanTable (O:=O) (B:=B) (P:=P) s).steps≤fanTableBudget N L := by
  have hrow (b : Fin B) := mapList_steps (fun p : Fin P => fanRun (O:=O) s (b,p))
    (List.finRange P) (fanBudget N L)
    (fun p _ => fanRun_steps s (b,p) N L hB hO hs hL hv hw)
  simp only [List.length_finRange] at hrow
  have ht := mapList_steps (fun b : Fin B => mapList (fun p : Fin P => fanRun (O:=O) s (b,p))
    (List.finRange P)) (List.finRange B) (P*(fanBudget N L+1)+1) (fun b _ => hrow b)
  simp only [List.length_finRange] at ht
  have hp := Nat.mul_le_mul hB hP
  have ht' : B*(P*(fanBudget N L+1)+1+1)≤N*(N*(fanBudget N L+1)+2) := by
    change B*(P*(fanBudget N L+1)+2)≤_
    gcongr
  have hb : (finRangeRun B).steps≤3*(N+1)^2 := (finRangeRun_steps B).trans (by gcongr)
  have hp : (finRangeRun P).steps≤3*(N+1)^2 := (finRangeRun_steps P).trans (by gcongr)
  simp only [fanTable,fanTableBudget,finRangeRun_result]
  nlinarith

end Q4.Candidate.ConstructionBitBaseline

#print axioms Q4.Candidate.ConstructionBitBaseline.fieldRun_decode
#print axioms Q4.Candidate.ConstructionBitBaseline.pointFieldRun_resources
#print axioms Q4.Candidate.ConstructionBitBaseline.fanRead_correct
#print axioms Q4.Candidate.ConstructionBitBaseline.fanTable_steps
