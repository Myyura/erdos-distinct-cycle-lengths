import Q4.Candidate.InsertionBitPredicates
import Q4.Candidate.GeometryExpression

/-! A charged finite grid enumeration. Unary loop counters are converted by
repeated binary-word addition. List construction, traversal and append are
part of the executed recurrences rather than external resource fields. -/
namespace Q4.Candidate.InsertionBit
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.GeometryExpression
open Q4.Candidate.ConvexSeparation Q4.Candidate.UniformInsertion

def unaryAdd (a : ℕ) : ℕ → Run ℕ
  | 0 => ⟨a,1⟩
  | b+1 => let r := unaryAdd a b; ⟨r.result+1,r.steps+1⟩

theorem unaryAdd_result (a b : ℕ) : (unaryAdd a b).result=a+b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [unaryAdd,ih,Nat.add_assoc]

theorem unaryAdd_steps (a b : ℕ) : (unaryAdd a b).steps=b+1 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [unaryAdd,ih,Nat.add_assoc]

/-- Compute the quadratic grid side using charged unary counter additions. -/
def gridSideRun : ℕ → Run ℕ
  | 0 => ⟨2,3⟩
  | n+1 => let r := gridSideRun n
      let a := unaryAdd r.result (n+1)
      let b := unaryAdd a.result (n+1)
      ⟨b.result,r.steps+a.steps+b.steps+3⟩

theorem gridSideRun_result (n : ℕ) : (gridSideRun n).result=gridSide n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gridSideRun,unaryAdd_result,ih,gridSide]; ring

theorem gridSideRun_steps (n : ℕ) : (gridSideRun n).steps≤10*(n+1)^2 := by
  induction n with
  | zero => norm_num [gridSideRun]
  | succ n ih => simp only [gridSideRun,unaryAdd_steps]; nlinarith

theorem gridSideRun_steps_grid (n : ℕ) : (gridSideRun n).steps≤100*(gridSide n+1)^2 := by
  apply (gridSideRun_steps n).trans
  dsimp [gridSide]
  gcongr <;> nlinarith

def unaryWord : ℕ → Run Word
  | 0 => ⟨[],1⟩
  | n+1 => let w := unaryWord n; let r := add w.result [true]
      ⟨r.result,w.steps+r.steps+2⟩

theorem unaryWord_value (n : ℕ) : value (unaryWord n).result=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unaryWord,add_value,ih,value,bit]

theorem unaryWord_length (n : ℕ) : (unaryWord n).result.length≤n+1 := by
  induction n with
  | zero => simp [unaryWord]
  | succ n ih =>
    have h := add_length (unaryWord n).result [true]
    simp only [unaryWord,List.length_cons,List.length_nil] at h ⊢
    omega

theorem unaryWord_steps (n : ℕ) : (unaryWord n).steps≤30*(n+1)^2 := by
  induction n with
  | zero => norm_num [unaryWord]
  | succ n ih =>
    have h := add_steps (unaryWord n).result [true]
    have hw := unaryWord_length n
    simp only [unaryWord,List.length_cons,List.length_nil] at h ⊢
    nlinarith

def mapRun {α β : Type*} (f : α → Run β) : List α → Run (List β)
  | [] => ⟨[],1⟩
  | a::as => let x := f a; let xs := mapRun f as
      ⟨x.result::xs.result,x.steps+xs.steps+2⟩

theorem mapRun_result {α β : Type*} (f : α → Run β) (xs : List α) :
    (mapRun f xs).result=xs.map (fun x => (f x).result) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapRun,ih]

theorem mapRun_steps {α β : Type*} (f : α → Run β) (xs : List α) (K : ℕ)
    (h : ∀x∈xs,(f x).steps≤K) : (mapRun f xs).steps≤xs.length*(K+2)+1 := by
  induction xs with
  | nil => simp [mapRun]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [mapRun,List.length_cons]
    nlinarith

def appendRun {α : Type*} : List α → List α → Run (List α)
  | [],ys => ⟨ys,1⟩
  | x::xs,ys => let r := appendRun xs ys; ⟨x::r.result,r.steps+1⟩

theorem appendRun_result {α : Type*} (xs ys : List α) : (appendRun xs ys).result=xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendRun,ih]

theorem appendRun_steps {α : Type*} (xs ys : List α) : (appendRun xs ys).steps=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendRun,ih,Nat.add_assoc]

def flatMapRun {α β : Type*} (f : α → Run (List β)) : List α → Run (List β)
  | [] => ⟨[],1⟩
  | x::xs => let a := f x; let b := flatMapRun f xs
      let r := appendRun a.result b.result
      ⟨r.result,a.steps+b.steps+r.steps+2⟩

theorem flatMapRun_result {α β : Type*} (f : α → Run (List β)) (xs : List α) :
    (flatMapRun f xs).result=xs.flatMap (fun x => (f x).result) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatMapRun,appendRun_result,ih]

theorem flatMapRun_steps {α β : Type*} (f : α → Run (List β)) (xs : List α) (K N : ℕ)
    (hk : ∀x∈xs,(f x).steps≤K) (hn : ∀x∈xs,(f x).result.length≤N) :
    (flatMapRun f xs).steps≤xs.length*(K+N+3)+1 := by
  induction xs with
  | nil => simp [flatMapRun]
  | cons x xs ih =>
    have hx := hk x (by simp)
    have hl := hn x (by simp)
    have hs := ih (fun y hy => hk y (by simp [hy])) (fun y hy => hn y (by simp [hy]))
    simp only [flatMapRun,appendRun_steps,List.length_cons]
    nlinarith

def finRangeRun : (n : ℕ) → Run (List (Fin n))
  | 0 => ⟨[],1⟩
  | n+1 => let xs := finRangeRun n
      let ys := mapRun (fun i : Fin n => (⟨i.succ,1⟩ : Run (Fin (n+1)))) xs.result
      ⟨0::ys.result,xs.steps+ys.steps+2⟩

theorem finRangeRun_result (n : ℕ) : (finRangeRun n).result=List.finRange n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finRangeRun,mapRun_result,ih,List.finRange_succ]

theorem finRangeRun_steps (n : ℕ) : (finRangeRun n).steps≤3*(n+1)^2 := by
  induction n with
  | zero => norm_num [finRangeRun]
  | succ n ih =>
    have h := mapRun_steps (fun i : Fin n => (⟨i.succ,1⟩ : Run (Fin (n+1))))
      (finRangeRun n).result 1 (by simp)
    rw [show (finRangeRun n).result.length=n by simp [finRangeRun_result]] at h
    simp only [finRangeRun]
    nlinarith

def gridPoint (r : RawPoint) (delta : RawRat) (mw : Word) {m : ℕ} (i j : Fin m) : Run RawPoint :=
  let iw := unaryWord i.val
  let jw := unaryWord j.val
  let p := rawInsertionPoint r delta mw iw.result jw.result
  ⟨p.result,iw.steps+jw.steps+p.steps+3⟩

theorem gridPoint_decode (r : RawPoint) (delta : RawRat) (mw : Word) {m : ℕ} (i j : Fin m)
    (hr : r.Valid) (hd : delta.Valid) (hm : value mw=m) :
    (gridPoint r delta mw i j).result.decode=insertionPoint r.decode delta.decode (i,j) :=
  actual_insertion_eq r delta mw _ _ hr hd (i,j) hm (unaryWord_value _) (unaryWord_value _)

theorem gridPoint_valid (r : RawPoint) (delta : RawRat) (mw : Word) {m : ℕ} (i j : Fin m)
    (hr : r.Valid) (hd : delta.Valid) : (gridPoint r delta mw i j).result.Valid :=
  rawInsertionPoint_valid r delta mw _ _ hr hd

def coordinateWidth (L m : ℕ) : ℕ := 4*(L+m+1)+10
def coordinateCost (L m : ℕ) : ℕ := 200000*(4*(L+m+1)+17)^2

theorem gridPoint_resources (r : RawPoint) (delta : RawRat) (mw : Word) {m : ℕ} (i j : Fin m)
    (L : ℕ) (hr : r.Valid) (hd : delta.Valid) (hwr : r.width≤L) (hwd : delta.width≤L)
    (hmw : mw.length≤m+1) :
    (gridPoint r delta mw i j).result.width≤coordinateWidth L m ∧
    (gridPoint r delta mw i j).steps≤coordinateCost L m := by
  have hi := unaryWord_length i.val
  have hj := unaryWord_length j.val
  have ci := unaryWord_steps i.val
  have cj := unaryWord_steps j.val
  have hiL : (unaryWord i.val).result.length≤L+m+1 := by omega
  have hjL : (unaryWord j.val).result.length≤L+m+1 := by omega
  have hw := rawInsertionPoint_resources r delta mw (unaryWord i.val).result
    (unaryWord j.val).result (L+m+1) (by omega) hr hd
    (by dsimp [RawPoint.width] at hwr; omega) (by omega) (by omega) hiL hjL
  have ci' : (unaryWord i.val).steps≤30*(L+m+1)^2 := ci.trans (by gcongr; omega)
  have cj' : (unaryWord j.val).steps≤30*(L+m+1)^2 := cj.trans (by gcongr; omega)
  constructor
  · exact max_le hw.1 hw.2.1
  · simp only [gridPoint,coordinateCost]
    nlinarith

def candidates (m : ℕ) (r : RawPoint) (delta : RawRat) : Run (List RawPoint) :=
  let is := finRangeRun m
  let mw := unaryWord m
  let ps := flatMapRun (fun i => mapRun (gridPoint r delta mw.result i) is.result) is.result
  ⟨ps.result,is.steps+mw.steps+ps.steps+3⟩

theorem candidates_result (m : ℕ) (r : RawPoint) (delta : RawRat) :
    (candidates m r delta).result=(List.finRange m).flatMap (fun i =>
      (List.finRange m).map (fun j => (gridPoint r delta (unaryWord m).result i j).result)) := by
  simp [candidates,flatMapRun_result,mapRun_result,finRangeRun_result]

theorem candidates_decode (M : ℕ) (r : RawPoint) (delta : RawRat)
    (hr : r.Valid) (hd : delta.Valid) :
    (candidates (gridSide M) r delta).result.map RawPoint.decode=
      EffectiveInsertion.candidates M r.decode delta.decode := by
  simp only [candidates_result,List.map_flatMap,List.map_map,Function.comp_def,
    gridPoint_decode r delta _ _ _ hr hd (unaryWord_value _),EffectiveInsertion.candidates]

theorem candidates_length (m : ℕ) (r : RawPoint) (delta : RawRat) :
    (candidates m r delta).result.length=m^2 := by
  simp [candidates_result,List.length_flatMap,pow_two]

theorem candidates_valid (m : ℕ) (r : RawPoint) (delta : RawRat)
    (hr : r.Valid) (hd : delta.Valid) : ∀p∈(candidates m r delta).result,p.Valid := by
  intro p hp
  rw [candidates_result] at hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact gridPoint_valid r delta _ _ _ hr hd

theorem candidates_width (m : ℕ) (r : RawPoint) (delta : RawRat) (L : ℕ)
    (hr : r.Valid) (hd : delta.Valid) (hwr : r.width≤L) (hwd : delta.width≤L) :
    ∀p∈(candidates m r delta).result,p.width≤coordinateWidth L m := by
  intro p hp
  rw [candidates_result] at hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact (gridPoint_resources r delta _ _ _ L hr hd hwr hwd (unaryWord_length m)).1

def candidatesBudget (L m : ℕ) : ℕ := (m+1)^2*(coordinateCost L m+50)

theorem candidates_steps (m : ℕ) (r : RawPoint) (delta : RawRat) (L : ℕ)
    (hr : r.Valid) (hd : delta.Valid) (hwr : r.width≤L) (hwd : delta.width≤L) :
    (candidates m r delta).steps≤candidatesBudget L m := by
  have hrow (i : Fin m) := mapRun_steps (gridPoint r delta (unaryWord m).result i)
    (finRangeRun m).result (coordinateCost L m) (fun j _ =>
      (gridPoint_resources r delta _ i j L hr hd hwr hwd (unaryWord_length m)).2)
  have hrow' (i : Fin m) : (mapRun (gridPoint r delta (unaryWord m).result i) (finRangeRun m).result).steps≤
      m*(coordinateCost L m+2)+1 := by simpa [finRangeRun_result] using hrow i
  have hflat := flatMapRun_steps (fun i => mapRun (gridPoint r delta (unaryWord m).result i)
    (finRangeRun m).result) (finRangeRun m).result (m*(coordinateCost L m+2)+1) m
    (fun i _ => hrow' i) (by simp [mapRun_result,finRangeRun_result])
  rw [show (finRangeRun m).result.length=m by simp [finRangeRun_result]] at hflat
  have hi := finRangeRun_steps m
  have hw := unaryWord_steps m
  simp only [candidates,candidatesBudget]
  nlinarith

#print axioms unaryAdd_result
#print axioms unaryAdd_steps
#print axioms gridSideRun_result
#print axioms gridSideRun_steps
#print axioms gridSideRun_steps_grid
#print axioms unaryWord_value
#print axioms unaryWord_length
#print axioms unaryWord_steps
#print axioms mapRun_result
#print axioms mapRun_steps
#print axioms appendRun_result
#print axioms appendRun_steps
#print axioms flatMapRun_result
#print axioms flatMapRun_steps
#print axioms finRangeRun_result
#print axioms finRangeRun_steps
#print axioms gridPoint_decode
#print axioms gridPoint_valid
#print axioms gridPoint_resources
#print axioms candidates_result
#print axioms candidates_decode
#print axioms candidates_length
#print axioms candidates_valid
#print axioms candidates_width
#print axioms candidates_steps
end Q4.Candidate.InsertionBit
