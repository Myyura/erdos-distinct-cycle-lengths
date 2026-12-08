import Q4.Candidate.BinaryWordArithmetic
import Q4.Candidate.DecisionVerifierBitExecution
import Q4.Candidate.ConstructionResourcesBaseline

/-! Structural integer summation for the baseline. Every arithmetic operation
executes the Boolean-word algorithms; the natural indices are unary loop
indices. Generic loop lemmas are instantiated by the fixed baseline routines. -/
namespace Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.BinaryWordArithmetic
open Q4.Candidate.CompleteDrawing
open scoped BigOperators

def negWord (x : SignedWord) : SignedWord := ⟨x.neg,x.pos⟩
@[simp] theorem negWord_decode (x : SignedWord) : (negWord x).decode = -x.decode := by
  simp [negWord,SignedWord.decode]
@[simp] theorem negWord_width (x : SignedWord) : (negWord x).width=x.width := by
  simp [negWord,SignedWord.width,Nat.add_comm]

def addWord (x y : SignedWord) : Run SignedWord :=
  let r := signedSub x (negWord y)
  ⟨r.result,r.steps+1⟩
@[simp] theorem addWord_decode (x y : SignedWord) :
    (addWord x y).result.decode=x.decode+y.decode := by
  simp [addWord,signedSub_decode]
theorem addWord_width (x y : SignedWord) :
    (addWord x y).result.width≤x.width+y.width+2 := by
  simpa [addWord] using signedSub_width x (negWord y)
theorem addWord_steps (x y : SignedWord) :
    (addWord x y).steps≤10*(x.width+y.width)+8 := by
  have h := signedSub_steps x (negWord y)
  simpa only [addWord,negWord_width,Nat.add_assoc] using Nat.add_le_add_right h 1

def minWord (x y : SignedWord) : Run SignedWord :=
  let c := signedCompare x y
  ⟨if c.result.1 then x else y,c.steps+1⟩
@[simp] theorem minWord_decode (x y : SignedWord) :
    (minWord x y).result.decode=min x.decode y.decode := by
  have h := (signedCompare_correct x y).1
  dsimp only [minWord]
  split_ifs with hc
  · exact (min_eq_left (le_of_lt (h.mp hc))).symm
  · have hn : y.decode≤x.decode := le_of_not_gt (fun ht => hc (h.mpr ht))
    exact (min_eq_right hn).symm
theorem minWord_width (x y : SignedWord) :
    (minWord x y).result.width≤max x.width y.width := by
  dsimp only [minWord]; split_ifs <;> simp
theorem minWord_steps (x y : SignedWord) :
    (minWord x y).steps≤20*(x.width+y.width)+31 := by
  exact Nat.add_le_add_right (signedCompare_steps x y) 1

def pureInt (x : SignedWord) : Run SignedWord := ⟨x,1⟩
def zeroRun : Run SignedWord := pureInt signedZero
def oneRun : Run SignedWord := pureInt signedOne
def addRun (x y : Run SignedWord) : Run SignedWord :=
  let r := addWord x.result y.result
  ⟨r.result,x.steps+y.steps+r.steps+1⟩
def subRun (x y : Run SignedWord) : Run SignedWord :=
  let r := signedSub x.result y.result
  ⟨r.result,x.steps+y.steps+r.steps+1⟩
def minRun (x y : Run SignedWord) : Run SignedWord :=
  let r := minWord x.result y.result
  ⟨r.result,x.steps+y.steps+r.steps+1⟩
def mulRun (x y : Run SignedWord) : Run SignedWord :=
  let r := signedMul x.result y.result
  ⟨r.result,x.steps+y.steps+r.steps+1⟩

@[simp] theorem addRun_decode (x y : Run SignedWord) :
    (addRun x y).result.decode=x.result.decode+y.result.decode := addWord_decode _ _
@[simp] theorem subRun_decode (x y : Run SignedWord) :
    (subRun x y).result.decode=x.result.decode-y.result.decode := signedSub_decode _ _
@[simp] theorem minRun_decode (x y : Run SignedWord) :
    (minRun x y).result.decode=min x.result.decode y.result.decode := minWord_decode _ _
@[simp] theorem mulRun_decode (x y : Run SignedWord) :
    (mulRun x y).result.decode=x.result.decode*y.result.decode := signedMul_decode _ _
@[simp] theorem zeroRun_decode : zeroRun.result.decode=0 := rfl
@[simp] theorem oneRun_decode : oneRun.result.decode=1 := rfl

def sumInt : (n : ℕ) → (Fin n→Run SignedWord) → Run SignedWord
  | 0,_ => zeroRun
  | n+1,f => addRun (sumInt n (fun i => f i.castSucc)) (f (Fin.last n))

@[simp] theorem sumInt_decode (n : ℕ) (f : Fin n→Run SignedWord) :
    (sumInt n f).result.decode=∑i,(f i).result.decode := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp [sumInt,ih,Fin.sum_univ_castSucc]

theorem sumInt_width (n W : ℕ) (f : Fin n→Run SignedWord)
    (hf : ∀i,(f i).result.width≤W) :
    (sumInt n f).result.width≤n*(W+2) := by
  induction n with
  | zero => simp [sumInt,zeroRun,pureInt,signedZero,SignedWord.width]
  | succ n ih =>
    have ht := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hh := hf (Fin.last n)
    have ha := addWord_width (sumInt n (fun i => f i.castSucc)).result (f (Fin.last n)).result
    change (addWord _ _).result.width≤_ at ⊢
    nlinarith

theorem sumInt_steps (n W T : ℕ) (f : Fin n→Run SignedWord)
    (hw : ∀i,(f i).result.width≤W) (ht : ∀i,(f i).steps≤T) :
    (sumInt n f).steps≤n*T+20*(n+1)^2*(W+2)+1 := by
  induction n with
  | zero => simp [sumInt,zeroRun,pureInt]
  | succ n ih =>
    have tt := ih (fun i => f i.castSucc) (fun i => hw i.castSucc) (fun i => ht i.castSucc)
    have tw := sumInt_width n W (fun i => f i.castSucc) (fun i => hw i.castSucc)
    have hh := ht (Fin.last n)
    have wh := hw (Fin.last n)
    have ha := addWord_steps (sumInt n (fun i => f i.castSucc)).result (f (Fin.last n)).result
    simp only [sumInt,addRun]
    nlinarith

def pairSum (a b : ℕ) (f : Fin a×Fin b→Run SignedWord) : Run SignedWord :=
  sumInt a (fun i => sumInt b (fun j => f (i,j)))
@[simp] theorem pairSum_decode (a b : ℕ) (f : Fin a×Fin b→Run SignedWord) :
    (pairSum a b f).result.decode=∑x,(f x).result.decode := by
  simp only [pairSum,sumInt_decode,Fintype.sum_prod_type]

def unaryCompare (i j : ℕ) : Run (Bool×Bool) :=
  let r := DecisionVerifier.Program.unaryCompare i j
  ⟨r.value,r.steps⟩
theorem unaryCompare_correct (i j : ℕ) :
    ((unaryCompare i j).result.1=true ↔ i<j) ∧
    ((unaryCompare i j).result.2=true ↔ i=j) :=
  DecisionVerifier.Program.unaryCompare_correct i j
theorem unaryCompare_steps (i j : ℕ) : (unaryCompare i j).steps ≤ i + j + 1 :=
  DecisionVerifier.Program.unaryCompare_steps i j

def innerSum (O : ℕ) (f : Inner O→Run SignedWord) : Run SignedWord :=
  pairSum O O (fun x =>
    let c := unaryCompare x.1.val x.2.val
    if h : c.result.1=true then
      let r := f ⟨x,(unaryCompare_correct _ _).1.mp h⟩
      ⟨r.result,c.steps+r.steps+1⟩
    else ⟨signedZero,c.steps+1⟩)

@[simp] theorem innerSum_decode (O : ℕ) (f : Inner O→Run SignedWord) :
    (innerSum O f).result.decode=∑e,(f e).result.decode := by
  rw [innerSum,pairSum_decode]
  have h := DecisionVerifier.edge_sum (N:=O)
    (fun x => if h:x.1<x.2 then (f ⟨x,h⟩).result.decode else 0)
  simp only [Fintype.sum_prod_type] at h ⊢
  convert h.symm using 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hc hj hj
    · rfl
    · exact (hj ((unaryCompare_correct _ _).1.mp hc)).elim
    · exact (hc ((unaryCompare_correct _ _).1.mpr hj)).elim
    · rfl
  · apply Finset.sum_congr rfl
    intro e _
    simp [e.property]

def readList {α : Type*} (d : α) : List α→ℕ→Run α
  | [],_ => ⟨d,1⟩
  | x::_,0 => ⟨x,1⟩
  | _::xs,n+1 => let r := readList d xs n; ⟨r.result,r.steps+1⟩
@[simp] theorem readList_result {α : Type*} (d : α) (xs : List α) (n : ℕ) :
    (readList d xs n).result=(xs[n]?).getD d := by
  induction xs generalizing n with
  | nil => simp [readList]
  | cons x xs ih => cases n <;> simp [readList,ih]
theorem readList_steps {α : Type*} (d : α) (xs : List α) (n : ℕ) :
    (readList d xs n).steps≤xs.length+1 := by
  induction xs generalizing n with
  | nil => simp [readList]
  | cons x xs ih => cases n <;> simp only [readList,List.length_cons] <;> first | omega | exact Nat.add_le_add_right (ih _) 1

def mapList {α β : Type*} (f : α→Run β) : List α→Run (List β)
  | [] => ⟨[],1⟩
  | x::xs => let a := f x; let b := mapList f xs; ⟨a.result::b.result,a.steps+b.steps+1⟩
@[simp] theorem mapList_result {α β : Type*} (f : α→Run β) (xs : List α) :
    (mapList f xs).result=xs.map (fun x => (f x).result) := by
  induction xs <;> simp_all [mapList]
theorem mapList_steps {α β : Type*} (f : α→Run β) (xs : List α) (T : ℕ)
    (hf : ∀x∈xs,(f x).steps≤T) : (mapList f xs).steps≤xs.length*(T+1)+1 := by
  induction xs with
  | nil => simp [mapList]
  | cons x xs ih =>
    have hh := hf x (by simp)
    have ht := ih (fun y hy => hf y (by simp [hy]))
    simp only [mapList,List.length_cons]
    nlinarith

/-- A shared bound on actual output storage and the recursive execution count. -/
def Bounded (r : Run SignedWord) (K : ℕ) : Prop := r.result.width≤K ∧ r.steps≤K

theorem Bounded.mono {r : Run SignedWord} {K J : ℕ} (h : Bounded r K) (hk : K≤J) :
    Bounded r J := ⟨h.1.trans hk,h.2.trans hk⟩

def joinBudget (K : ℕ) : ℕ := 100*(K+1)
def mulBudget (K : ℕ) : ℕ := 2000*(K+1)^2
def loopBudget (n K : ℕ) : ℕ := 100*(n+1)^2*(K+1)

theorem addRun_bounded (x y : Run SignedWord) (K : ℕ)
    (hx : Bounded x K) (hy : Bounded y K) : Bounded (addRun x y) (joinBudget K) := by
  have hw := addWord_width x.result y.result
  have ht := addWord_steps x.result y.result
  dsimp only [Bounded,addRun,joinBudget]
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

theorem subRun_bounded (x y : Run SignedWord) (K : ℕ)
    (hx : Bounded x K) (hy : Bounded y K) : Bounded (subRun x y) (joinBudget K) := by
  have hw := signedSub_width x.result y.result
  have ht := signedSub_steps x.result y.result
  dsimp only [Bounded,subRun,joinBudget]
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

theorem minRun_bounded (x y : Run SignedWord) (K : ℕ)
    (hx : Bounded x K) (hy : Bounded y K) : Bounded (minRun x y) (joinBudget K) := by
  have hw := minWord_width x.result y.result
  have ht := minWord_steps x.result y.result
  have hm : max x.result.width y.result.width≤K := max_le hx.1 hy.1
  dsimp only [Bounded,minRun,joinBudget]
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

theorem mulRun_bounded (x y : Run SignedWord) (K : ℕ)
    (hx : Bounded x K) (hy : Bounded y K) : Bounded (mulRun x y) (mulBudget K) := by
  have hw := signedMul_width x.result y.result
  have ht := signedMul_steps x.result y.result
  have ht' : (signedMul x.result y.result).steps≤400*(2*K+1)^2 :=
    ht.trans (by
      have hxw := hx.1
      have hyw := hy.1
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      omega)
  dsimp only [Bounded,mulRun,mulBudget]
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

theorem sumInt_bounded (n K : ℕ) (f : Fin n→Run SignedWord)
    (hf : ∀i,Bounded (f i) K) : Bounded (sumInt n f) (loopBudget n K) := by
  have hw := sumInt_width n K f (fun i => (hf i).1)
  have ht := sumInt_steps n K K f (fun i => (hf i).1) (fun i => (hf i).2)
  dsimp only [Bounded,loopBudget]
  constructor <;> nlinarith

theorem loopBudget_mono {n m K J : ℕ} (hn : n≤m) (hk : K≤J) :
    loopBudget n K≤loopBudget m J := by dsimp [loopBudget]; gcongr

theorem pairSum_bounded (a b N K : ℕ) (ha : a≤N) (hb : b≤N)
    (f : Fin a×Fin b→Run SignedWord) (hf : ∀x,Bounded (f x) K) :
    Bounded (pairSum a b f) (loopBudget N (loopBudget N K)) := by
  apply (sumInt_bounded a (loopBudget N K) _ ?_).mono (loopBudget_mono ha (le_refl _))
  intro i
  exact (sumInt_bounded b K _ (fun j => hf (i,j))).mono (loopBudget_mono hb (le_refl _))

theorem innerSum_bounded (O N K : ℕ) (hO : O≤N) (f : Inner O→Run SignedWord)
    (hf : ∀e,Bounded (f e) K) :
    Bounded (innerSum O f) (loopBudget N (loopBudget N (K+2*N+2))) := by
  apply pairSum_bounded O O N _ hO hO
  intro x
  have hc := unaryCompare_steps x.1.val x.2.val
  have hx := x.1.isLt
  have hy := x.2.isLt
  dsimp only
  split_ifs with h
  · have hh := hf ⟨x,(unaryCompare_correct _ _).1.mp h⟩
    have hhw := hh.1
    have hht := hh.2
    dsimp only [Bounded]
    constructor <;> omega
  · dsimp only [Bounded,signedZero,SignedWord.width,List.length_nil]
    constructor <;> omega

def natRun (n : ℕ) : Run SignedWord := sumInt n (fun _ => oneRun)
@[simp] theorem natRun_decode (n : ℕ) : (natRun n).result.decode=(n:ℤ) := by
  simp [natRun]
theorem natRun_bounded (n N : ℕ) (hn : n≤N) : Bounded (natRun n) (loopBudget N 1) := by
  exact (sumInt_bounded n 1 _ (fun _ => ⟨by decide,by decide⟩)).mono (loopBudget_mono hn (le_refl _))

end Q4.Candidate.ConstructionBitBaseline

#print axioms Q4.Candidate.ConstructionBitBaseline.sumInt_decode
#print axioms Q4.Candidate.ConstructionBitBaseline.sumInt_width
#print axioms Q4.Candidate.ConstructionBitBaseline.sumInt_steps
#print axioms Q4.Candidate.ConstructionBitBaseline.innerSum_decode
