import Q4.Candidate.ConstructionResources
import Q4.Candidate.DecisionVerifier

/-! Actual recursive baseline evaluation with a materialized frozen-fan table.
All original/frame/program edges remain present. The runtime counters include
list reads; geometry predicates are the fixed-size leaf events described in
`ConstructionResources`, not unit-cost bit operations. -/
namespace Q4.Candidate.ConstructionResources
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProposedPalette
open Q4.Candidate.ConvexBackground
open scoped BigOperators

/-- Product-index loops avoid any choice-based finite-type enumeration. -/
def pairSumRun {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : Fin a×Fin b→Run α) : Run α :=
  sumRun a (fun i => sumRun b (fun j => f (i,j)))

theorem pairSumRun_value {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : Fin a×Fin b→Run α) :
    (pairSumRun a b f).value=∑x,(f x).value := by
  simp only [pairSumRun,sumRun_value,Fintype.sum_prod_type]

theorem pairSumRun_steps_le {α : Type*} [AddCommMonoid α] (a b N c : ℕ)
    (hN : 1≤N) (ha : a≤N) (hb : b≤N) (f : Fin a×Fin b→Run α) (hf : ∀x,(f x).steps≤c) :
    (pairSumRun a b f).steps≤N^2*(c+6) := by
  have hi (i : Fin a) := sumRun_steps_le b c (fun j => f (i,j)) (fun j => hf (i,j))
  have ho := sumRun_steps_le a (b*(c+2)+1) (fun i => sumRun b (fun j => f (i,j))) hi
  have hm := Nat.mul_le_mul ha hb
  have hp := Nat.mul_le_mul_right (c+2) hm
  unfold pairSumRun
  nlinarith [Nat.one_le_pow 2 N hN]

def innerSumRun {α : Type*} [AddCommMonoid α] (O : ℕ) (f : Inner O→Run α) : Run α :=
  pairSumRun O O (fun x => if h:x.1<x.2 then f ⟨x,h⟩ else ⟨0,1⟩)

theorem innerSumRun_value {α : Type*} [AddCommMonoid α] (O : ℕ) (f : Inner O→Run α) :
    (innerSumRun O f).value=∑e,(f e).value := by
  rw [innerSumRun,pairSumRun_value]
  have h := DecisionVerifier.edge_sum (N:=O) (fun x => if h:x.1<x.2 then (f ⟨x,h⟩).value else 0)
  simp only [Fintype.sum_prod_type] at h ⊢
  convert h.symm using 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> rfl
  · apply Finset.sum_congr rfl
    intro e _
    simp [e.property]

theorem innerSumRun_steps_le {α : Type*} [AddCommMonoid α] (O N c : ℕ)
    (hN : 1≤N) (hO : O≤N) (hc : 1≤c) (f : Inner O→Run α) (hf : ∀e,(f e).steps≤c) :
    (innerSumRun O f).steps≤N^2*(c+6) := by
  apply pairSumRun_steps_le O O N c hN hO hO
  intro x
  split
  · exact hf _
  · exact hc

def readRun {α : Type*} (d : α) : List α→ℕ→Run α
  | [], _ => ⟨d,1⟩
  | x::_, 0 => ⟨x,1⟩
  | _::xs, n+1 => let tail := readRun d xs n; ⟨tail.value,tail.steps+1⟩

theorem readRun_value {α : Type*} (d : α) (xs : List α) (n : ℕ) :
    (readRun d xs n).value=(xs[n]?).getD d := by
  induction xs generalizing n with
  | nil => simp [readRun]
  | cons x xs ih => cases n <;> simp [readRun,ih]

theorem readRun_steps {α : Type*} (d : α) (xs : List α) (n : ℕ) :
    (readRun d xs n).steps≤xs.length+1 := by
  induction xs generalizing n with
  | nil => simp [readRun]
  | cons x xs ih =>
    cases n with
    | zero => simp [readRun]
    | succ n => simpa only [readRun,List.length_cons] using Nat.add_le_add_right (ih n) 1

def fanColorRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (t : Fin B×Fin P) : Run Bool :=
  let field := pairSumRun B O (fun x => ⟨if Cross ys ts rs (T t) (.inl x)
    then Q4.JointProbe.spin (ComputedBackground.canonical x) else 0,1⟩)
  ⟨decide (field.value<0),field.steps+1⟩

theorem fanColorRun_value {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (t : Fin B×Fin P) : (fanColorRun ys ts rs t).value=ComputedBackground.fans ys ts rs t := by
  simp only [fanColorRun,pairSumRun_value,ComputedBackground.fans,ComputedBackground.field]
  congr 1

def fanTableRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) : Run (List (List Bool)) :=
  mapRun (fun b : Fin B => mapRun (fun p : Fin P => fanColorRun ys ts rs (b,p))
    (List.finRange P)) (List.finRange B)

def fanReadRun {B P : ℕ} (cache : List (List Bool)) (t : Fin B×Fin P) : Run Bool :=
  let row := readRun [] cache t.1.val
  let cell := readRun false row.value t.2.val
  ⟨cell.value,row.steps+cell.steps⟩

theorem fanReadRun_value {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (t : Fin B×Fin P) :
    (fanReadRun (fanTableRun ys ts rs).value t).value=ComputedBackground.fans ys ts rs t := by
  simp [fanReadRun,fanTableRun,mapRun_value,readRun_value,fanColorRun_value,t.1.isLt,t.2.isLt]

def gridValueRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Bool) : Run ℚ :=
  let unary := pairSumRun B O (fun x => pairSumRun B P (fun t =>
    let color := tau t
    ⟨ComputedBackground.atom ys ts rs (.inl x) (T t) (xi x) color.value,color.steps+1⟩))
  let mono := pairSumRun B O (fun x => pairSumRun B O (fun y =>
    ⟨if (x.1<y.1 ∧ x.2<y.2) ∧ xi x=xi y then 1 else 0,1⟩))
  ⟨unary.value+mono.value,unary.steps+mono.steps+1⟩

theorem gridValueRun_value {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Bool) :
    (gridValueRun ys ts rs tau xi).value=ComputedBackground.gridValue ys ts rs (fun t => (tau t).value) xi := by
  simp only [gridValueRun,pairSumRun_value,ComputedBackground.gridValue,ComputedBackground.unary,
    ComputedBackground.gridMono,Fintype.sum_prod_type]

def phaseValueRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) : Run ℚ :=
  let initial := gridValueRun ys ts rs tau ComputedBackground.canonical
  let corrections := pairSumRun B O (fun v =>
    let flipped := gridValueRun ys ts rs tau (Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v)
    ⟨min 0 (flipped.value-initial.value),flipped.steps+2⟩)
  ⟨initial.value+corrections.value,initial.steps+corrections.steps+1⟩

theorem phaseValueRun_value {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (ht : ∀t,(tau t).value=ComputedBackground.fans ys ts rs t) :
    (phaseValueRun ys ts rs tau).value=ComputedBackground.phaseValue ys ts rs := by
  have he : (fun t => (tau t).value)=ComputedBackground.fans ys ts rs := funext ht
  simp only [phaseValueRun,pairSumRun_value,gridValueRun_value,he,ComputedBackground.phaseValue,
    ComputedBackground.delta]

def fanValueRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) : Run ℚ :=
  let pairs := pairSumRun B P (fun t => pairSumRun B P (fun u =>
    let ct := tau t
    let cu := tau u
    ⟨ComputedBackground.atom ys ts rs (T t) (T u) ct.value cu.value,ct.steps+cu.steps+1⟩))
  ⟨pairs.value/2,pairs.steps+1⟩

theorem fanValueRun_value {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (ht : ∀t,(tau t).value=ComputedBackground.fans ys ts rs t) :
    (fanValueRun ys ts rs tau).value=ComputedBackground.fanValue ys ts rs := by
  simp only [fanValueRun,pairSumRun_value,ht,ComputedBackground.fanValue]

def coreUnaryRun {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool) : Run ℚ :=
  let pal := innerSumRun O (fun f => ⟨if ComputedCore.chosen site f then
    ComputedBackground.atom ys ts rs (C e) (C f) c (paletteBit site f) else 0,1⟩)
  let fan := pairSumRun B P (fun t =>
    let ct := tau t
    ⟨ComputedBackground.atom ys ts rs (C e) (T t) c ct.value,ct.steps+1⟩)
  ⟨pal.value+fan.value,pal.steps+fan.steps+1⟩

theorem coreUnaryRun_value {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool) :
    (coreUnaryRun ys ts rs site tau e c).value=
      ComputedCore.unary ys ts rs site (fun t => (tau t).value) e c := by
  simp only [coreUnaryRun,innerSumRun_value,pairSumRun_value,ComputedCore.unary,
    ComputedCore.paletteCost,ComputedCore.fanUnary]

def coreBaseRun {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) : Run ℚ :=
  let pp := innerSumRun O (fun e => innerSumRun O (fun f =>
    ⟨if ComputedCore.chosen site e && ComputedCore.chosen site f then
      ComputedBackground.atom ys ts rs (C e) (C f) (paletteBit site e) (paletteBit site f) else 0,1⟩))
  let pf := innerSumRun O (fun e => pairSumRun B P (fun t =>
    let ct := tau t
    ⟨if ComputedCore.chosen site e then ComputedBackground.atom ys ts rs (C e) (T t)
      (paletteBit site e) ct.value else 0,ct.steps+1⟩))
  let free := innerSumRun O (fun e =>
    let lo := coreUnaryRun ys ts rs site tau e false
    let hi := coreUnaryRun ys ts rs site tau e true
    ⟨if ComputedCore.chosen site e then 0 else min lo.value hi.value,lo.steps+hi.steps+2⟩)
  ⟨pp.value/2+pf.value+free.value,pp.steps+pf.steps+free.steps+3⟩

theorem coreBaseRun_value {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) :
    (coreBaseRun ys ts rs site tau).value=
      ComputedCore.baseFloor ys ts rs site (fun t => (tau t).value) := by
  simp only [coreBaseRun,innerSumRun_value,pairSumRun_value,coreUnaryRun_value,
    ComputedCore.baseFloor,ComputedCore.baseline,ComputedCore.fanUnary]
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : ComputedCore.chosen site e <;> simp [h]

/-- Compute the fan table exactly once, and retain it throughout baseline
evaluation. The initial canonical grid value is likewise reused by all flips. -/
def baselineRun {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) : Run ℚ :=
  let cache := fanTableRun ys ts rs
  let tau := fanReadRun cache.value
  let phase := phaseValueRun ys ts rs tau
  let fan := fanValueRun ys ts rs tau
  let core := coreBaseRun ys ts rs site tau
  ⟨phase.value+fan.value+knownZ B+core.value+knownZ D,
    cache.steps+phase.steps+fan.steps+core.steps+6⟩

theorem baselineRun_value {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) :
    (baselineRun ys ts rs site D).value=ActualReductionValue.baseline ys ts rs site D := by
  simp only [baselineRun,phaseValueRun_value _ _ _ _ (fanReadRun_value ys ts rs),
    fanValueRun_value _ _ _ _ (fanReadRun_value ys ts rs),coreBaseRun_value,
    fanReadRun_value,ActualReductionValue.baseline,ComputedBackground.background]

private theorem mapRun_steps_le {α β : Type*} (f : α→Run β) (xs : List α) (c : ℕ)
    (hf : ∀x∈xs,(f x).steps≤c) : (mapRun f xs).steps≤xs.length*(c+1)+1 := by
  induction xs with
  | nil => simp [mapRun]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (fun y hy => hf y (by simp [hy]))
    simp only [mapRun,List.length_cons]
    nlinarith

theorem fanReadRun_steps {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (t : Fin B×Fin P) : (fanReadRun (fanTableRun ys ts rs).value t).steps≤B+P+2 := by
  have hl : (fanTableRun ys ts rs).value.length=B := by simp [fanTableRun,mapRun_value]
  have hr : (readRun [] (fanTableRun ys ts rs).value t.1.val).value.length=P := by
    simp [fanTableRun,mapRun_value,readRun_value,t.1.isLt]
  have h1 := readRun_steps [] (fanTableRun ys ts rs).value t.1.val
  have h2 := readRun_steps false (readRun [] (fanTableRun ys ts rs).value t.1.val).value t.2.val
  rw [hl] at h1
  rw [hr] at h2
  dsimp only [fanReadRun]
  omega

theorem fanTableRun_steps {O B P : ℕ} (N : ℕ) (hN : 1≤N) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) :
    (fanTableRun ys ts rs).steps≤12*N^4 := by
  have hn2 : 1≤N^2 := Nat.one_le_pow 2 N hN
  have hc (t : Fin B×Fin P) : (fanColorRun ys ts rs t).steps≤8*N^2 := by
    have hh := pairSumRun_steps_le B O N 1 hN hB hO
      (fun x => (⟨if Cross ys ts rs (T t) (.inl x)
        then Q4.JointProbe.spin (ComputedBackground.canonical x) else 0,1⟩ : Run ℤ)) (fun _ => le_refl _)
    unfold fanColorRun
    nlinarith
  have hi (b : Fin B) := mapRun_steps_le (fun p : Fin P => fanColorRun ys ts rs (b,p))
    (List.finRange P) (8*N^2) (fun p _ => hc (b,p))
  simp only [List.length_finRange] at hi
  have ho := mapRun_steps_le (fun b : Fin B => mapRun (fun p : Fin P => fanColorRun ys ts rs (b,p))
    (List.finRange P)) (List.finRange B) (P*(8*N^2+1)+1) (fun b _ => hi b)
  simp only [List.length_finRange] at ho
  have hm := Nat.mul_le_mul hB hP
  have hmp := Nat.mul_le_mul_right (8*N^2+1) hm
  have hN4 : N≤N^4 := by simpa only [pow_one] using Nat.pow_le_pow_right hN (by decide : 1≤4)
  have hN24 : N^2≤N^4 := Nat.pow_le_pow_right hN (by decide : 2≤4)
  unfold fanTableRun
  nlinarith [Nat.one_le_pow 4 N hN]

private theorem gridValueRun_steps {O B P : ℕ} (N : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (ht : ∀t,(tau t).steps≤4*N^2) (xi : Fin B×Fin O→Bool) :
    (gridValueRun ys ts rs tau xi).steps≤32*N^6 := by
  have h24 : N^2≤N^4 := Nat.pow_le_pow_right hN (by decide : 2≤4)
  have h26 : N^2≤N^6 := Nat.pow_le_pow_right hN (by decide : 2≤6)
  have h46 : N^4≤N^6 := Nat.pow_le_pow_right hN (by decide : 4≤6)
  have h1 : 1≤N^2 := Nat.one_le_pow 2 N hN
  have hi (x : Fin B×Fin O) : (pairSumRun B P (fun t =>
      let color := tau t
      (⟨ComputedBackground.atom ys ts rs (.inl x) (T t) (xi x) color.value,color.steps+1⟩ : Run ℚ))).steps≤11*N^4 := by
    have hh := pairSumRun_steps_le B P N (5*N^2) hN hB hP
      (fun t => (⟨ComputedBackground.atom ys ts rs (.inl x) (T t) (xi x) (tau t).value,
        (tau t).steps+1⟩ : Run ℚ)) (fun t => by have hh := ht t; dsimp only; omega)
    nlinarith
  have hu := pairSumRun_steps_le B O N (11*N^4) hN hB hO _ hi
  have hm (x : Fin B×Fin O) := pairSumRun_steps_le B O N 1 hN hB hO
    (fun y => (⟨if (x.1<y.1 ∧ x.2<y.2) ∧ xi x=xi y then 1 else 0,1⟩ : Run ℚ)) (fun _ => le_refl _)
  have hmono := pairSumRun_steps_le B O N (7*N^2) hN hB hO
    (fun x => pairSumRun B O (fun y =>
      (⟨if (x.1<y.1 ∧ x.2<y.2) ∧ xi x=xi y then 1 else 0,1⟩ : Run ℚ)))
    (fun x => by simpa only [show 1+6=7 by rfl,Nat.mul_comm] using hm x)
  dsimp only [gridValueRun]
  nlinarith [Nat.one_le_pow 6 N hN]

private theorem phaseValueRun_steps {O B P : ℕ} (N : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (ht : ∀t,(tau t).steps≤4*N^2) :
    (phaseValueRun ys ts rs tau).steps≤73*N^8 := by
  have hg := gridValueRun_steps N hN hO hB hP ys ts rs tau ht
  have h1 : 1≤N^6 := Nat.one_le_pow 6 N hN
  have hc := pairSumRun_steps_le B O N (34*N^6) hN hB hO
    (fun v =>
      let flipped := gridValueRun ys ts rs tau (Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v)
      (⟨min 0 (flipped.value-(gridValueRun ys ts rs tau ComputedBackground.canonical).value),
        flipped.steps+2⟩ : Run ℚ))
    (fun v => by have hh := hg (Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v); dsimp only; omega)
  have h68 : N^6≤N^8 := Nat.pow_le_pow_right hN (by decide : 6≤8)
  have h28 : N^2≤N^8 := Nat.pow_le_pow_right hN (by decide : 2≤8)
  dsimp only [phaseValueRun]
  nlinarith [hg ComputedBackground.canonical,Nat.one_le_pow 8 N hN]

private theorem fanValueRun_steps {O B P : ℕ} (N : ℕ) (hN : 1≤N)
    (hB : B≤N) (hP : P≤N) (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (ht : ∀t,(tau t).steps≤4*N^2) :
    (fanValueRun ys ts rs tau).steps≤22*N^6 := by
  have h1 := Nat.one_le_pow 2 N hN
  have h24 : N^2≤N^4 := Nat.pow_le_pow_right hN (by decide : 2≤4)
  have h26 : N^2≤N^6 := Nat.pow_le_pow_right hN (by decide : 2≤6)
  have hi (t : Fin B×Fin P) : (pairSumRun B P (fun u =>
      let ct := tau t
      let cu := tau u
      (⟨ComputedBackground.atom ys ts rs (T t) (T u) ct.value cu.value,ct.steps+cu.steps+1⟩ : Run ℚ))).steps≤15*N^4 := by
    have hh := pairSumRun_steps_le B P N (9*N^2) hN hB hP
      (fun u => (⟨ComputedBackground.atom ys ts rs (T t) (T u) (tau t).value (tau u).value,
        (tau t).steps+(tau u).steps+1⟩ : Run ℚ)) (fun u => by have h1 := ht t; have h2 := ht u; dsimp only; omega)
    nlinarith
  have hh := pairSumRun_steps_le B P N (15*N^4) hN hB hP _ hi
  dsimp only [fanValueRun]
  nlinarith [Nat.one_le_pow 6 N hN]

private theorem coreUnaryRun_steps {O B P S : ℕ} (N : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) (ht : ∀t,(tau t).steps≤4*N^2)
    (e : Inner O) (c : Bool) : (coreUnaryRun ys ts rs site tau e c).steps≤19*N^4 := by
  have h1 := Nat.one_le_pow 2 N hN
  have hp := innerSumRun_steps_le O N 1 hN hO (by omega)
    (fun f => (⟨if ComputedCore.chosen site f then
      ComputedBackground.atom ys ts rs (C e) (C f) c (paletteBit site f) else 0,1⟩ : Run ℚ)) (fun _ => le_refl _)
  have hf := pairSumRun_steps_le B P N (5*N^2) hN hB hP
    (fun t => (⟨ComputedBackground.atom ys ts rs (C e) (T t) c (tau t).value,(tau t).steps+1⟩ : Run ℚ))
    (fun t => by have hh := ht t; dsimp only; omega)
  have h24 : N^2≤N^4 := Nat.pow_le_pow_right hN (by decide : 2≤4)
  dsimp only [coreUnaryRun]
  nlinarith [Nat.one_le_pow 4 N hN]

private theorem coreBaseRun_steps {O B P S : ℕ} (N : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) (ht : ∀t,(tau t).steps≤4*N^2) :
    (coreBaseRun ys ts rs site tau).steps≤79*N^6 := by
  have h1 := Nat.one_le_pow 2 N hN
  have h24 : N^2≤N^4 := Nat.pow_le_pow_right hN (by decide : 2≤4)
  have h26 : N^2≤N^6 := Nat.pow_le_pow_right hN (by decide : 2≤6)
  have h46 : N^4≤N^6 := Nat.pow_le_pow_right hN (by decide : 4≤6)
  have hpi (e : Inner O) := innerSumRun_steps_le O N 1 hN hO (by omega)
    (fun f => (⟨if ComputedCore.chosen site e && ComputedCore.chosen site f then
      ComputedBackground.atom ys ts rs (C e) (C f) (paletteBit site e) (paletteBit site f) else 0,1⟩ : Run ℚ))
    (fun _ => le_refl _)
  have hpp := innerSumRun_steps_le O N (7*N^2) hN hO (by omega)
    (fun e => innerSumRun O (fun f =>
      (⟨if ComputedCore.chosen site e && ComputedCore.chosen site f then
        ComputedBackground.atom ys ts rs (C e) (C f) (paletteBit site e) (paletteBit site f) else 0,1⟩ : Run ℚ)))
    (fun e => by simpa only [show 1+6=7 by rfl,Nat.mul_comm] using hpi e)
  have hfi (e : Inner O) : (pairSumRun B P (fun t =>
      let ct := tau t
      (⟨if ComputedCore.chosen site e then ComputedBackground.atom ys ts rs (C e) (T t)
        (paletteBit site e) ct.value else 0,ct.steps+1⟩ : Run ℚ))).steps≤11*N^4 := by
    have hh := pairSumRun_steps_le B P N (5*N^2) hN hB hP
      (fun t => (⟨if ComputedCore.chosen site e then ComputedBackground.atom ys ts rs (C e) (T t)
        (paletteBit site e) (tau t).value else 0,(tau t).steps+1⟩ : Run ℚ)) (fun t => by have hh := ht t; dsimp only; omega)
    nlinarith
  have hpf := innerSumRun_steps_le O N (11*N^4) hN hO (by nlinarith) _ hfi
  have hu := coreUnaryRun_steps N hN hO hB hP ys ts rs site tau ht
  have hfree := innerSumRun_steps_le O N (40*N^4) hN hO (by nlinarith)
    (fun e =>
      let lo := coreUnaryRun ys ts rs site tau e false
      let hi := coreUnaryRun ys ts rs site tau e true
      (⟨if ComputedCore.chosen site e then 0 else min lo.value hi.value,lo.steps+hi.steps+2⟩ : Run ℚ))
    (fun e => by have h0 := hu e false; have h1 := hu e true; dsimp only; nlinarith [Nat.one_le_pow 4 N hN])
  dsimp only [coreBaseRun]
  nlinarith [Nat.one_le_pow 6 N hN]

/-- A polynomial bound on the actual evaluator, including fan-table
construction and every list access during all canonical flip and core sums. -/
theorem baselineRun_polynomial {O B P S : ℕ} (N : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) : (baselineRun ys ts rs site D).steps≤256*N^8 := by
  let tau : Fin B×Fin P→Run Bool := fanReadRun (fanTableRun ys ts rs).value
  have ht (t : Fin B×Fin P) : (tau t).steps≤4*N^2 := by
    have hh := fanReadRun_steps ys ts rs t
    dsimp [tau]
    nlinarith
  have hcache := fanTableRun_steps N hN hO hB hP ys ts rs
  have hphase := phaseValueRun_steps N hN hO hB hP ys ts rs tau ht
  have hfan := fanValueRun_steps N hN hB hP ys ts rs tau ht
  have hcore := coreBaseRun_steps N hN hO hB hP ys ts rs site tau ht
  have h48 : N^4≤N^8 := Nat.pow_le_pow_right hN (by decide : 4≤8)
  have h68 : N^6≤N^8 := Nat.pow_le_pow_right hN (by decide : 6≤8)
  unfold baselineRun
  change (fanTableRun ys ts rs).steps+(phaseValueRun ys ts rs tau).steps+
    (fanValueRun ys ts rs tau).steps+(coreBaseRun ys ts rs site tau).steps+6≤_
  nlinarith [Nat.one_le_pow 8 N hN]

#print axioms fanReadRun_steps
#print axioms fanTableRun_steps
#print axioms baselineRun_polynomial

#print axioms pairSumRun_value
#print axioms pairSumRun_steps_le
#print axioms innerSumRun_value
#print axioms innerSumRun_steps_le
#print axioms fanReadRun_value
#print axioms gridValueRun_value
#print axioms phaseValueRun_value
#print axioms fanValueRun_value
#print axioms coreUnaryRun_value
#print axioms coreBaseRun_value
#print axioms baselineRun_value

end Q4.Candidate.ConstructionResources
