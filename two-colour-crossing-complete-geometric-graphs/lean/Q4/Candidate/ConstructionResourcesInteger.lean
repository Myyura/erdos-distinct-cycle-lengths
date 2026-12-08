import Q4.Candidate.ThresholdEncoding
import Q4.Candidate.ConstructionResourcesBaseline

/-! Integer-only evaluation after geometric predicates have been evaluated.
Every cost atom is 0/1. The baseline denominator is cleared once and for all
by multiplying by four; the final signed threshold is an integer Euclidean
quotient. No rational-sum denominator growth or gcd normalization is needed
in this cost/threshold stage. -/
namespace Q4.Candidate.ConstructionResourcesInteger
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProposedPalette
open Q4.Candidate.ConvexBackground
open scoped BigOperators

variable {O B P S : ℕ}

def atom (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (e f : Edge O B P) (c d : Bool) : ℤ :=
  if Cross ys ts rs e f ∧ c=d then 1 else 0

def gridValue (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Bool) (xi : Fin B×Fin O→Bool) : ℤ :=
  (∑x,∑t,atom ys ts rs (.inl x) (T t) (xi x) (tau t))+
  ∑p : (Fin B×Fin O)×(Fin B×Fin O),
    if (p.1.1<p.2.1 ∧ p.1.2<p.2.2) ∧ xi p.1=xi p.2 then 1 else 0

def phaseValue (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Bool) : ℤ :=
  let initial := gridValue ys ts rs tau ComputedBackground.canonical
  initial+∑v, min 0 (gridValue ys ts rs tau
    (Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v)-initial)

def fanTwice (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Bool) : ℤ :=
  ∑t,∑u,atom ys ts rs (T t) (T u) (tau t) (tau u)

def coreUnary (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Bool) (e : Inner O) (c : Bool) : ℤ :=
  (∑f : Inner O, if ComputedCore.chosen site f then atom ys ts rs (C e) (C f) c (paletteBit site f) else 0)+
  ∑t,atom ys ts rs (C e) (T t) c (tau t)

def coreTwice (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Bool) : ℤ :=
  (∑e : Inner O,∑f : Inner O, if ComputedCore.chosen site e && ComputedCore.chosen site f then
    atom ys ts rs (C e) (C f) (paletteBit site e) (paletteBit site f) else 0)+
  2*(∑e : Inner O, if ComputedCore.chosen site e then
    (∑t,atom ys ts rs (C e) (T t) (paletteBit site e) (tau t)) else 0)+
  2*(∑e : Inner O, if ComputedCore.chosen site e then 0 else
    min (coreUnary ys ts rs site tau e false) (coreUnary ys ts rs site tau e true))

def knownFour (n : ℕ) : ℤ :=
  ((n/2:ℕ):ℤ)*(((n-1)/2:ℕ):ℤ)*(((n-2)/2:ℕ):ℤ)*(((n-3)/2:ℕ):ℤ)

/-- This evaluator accepts a previously materialized fan table. -/
def baselineFourWith (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Bool) (D : ℕ) : ℤ :=
  4*phaseValue ys ts rs tau+2*fanTwice ys ts rs tau+knownFour B+
    2*coreTwice ys ts rs site tau+knownFour D

/-- A direct executable wrapper; an implementation may cache the equal fan
values once, as the counted baseline evaluator does. -/
def baselineFour (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) : ℤ :=
  baselineFourWith ys ts rs site (ComputedBackground.fans ys ts rs) D

theorem atom_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (e f : Edge O B P) (c d : Bool) :
    (atom ys ts rs e f c d:ℚ)=ComputedBackground.atom ys ts rs e f c d := by
  unfold atom ComputedBackground.atom
  split_ifs <;> rfl

theorem gridValue_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Bool) (xi : Fin B×Fin O→Bool) :
    (gridValue ys ts rs tau xi:ℚ)=ComputedBackground.gridValue ys ts rs tau xi := by
  simp only [gridValue,Int.cast_add,Int.cast_sum,atom_cast,Int.cast_ite,Int.cast_one,Int.cast_zero,
    ComputedBackground.gridValue,ComputedBackground.unary,ComputedBackground.gridMono]

theorem phaseValue_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) :
    (phaseValue ys ts rs (ComputedBackground.fans ys ts rs):ℚ)=ComputedBackground.phaseValue ys ts rs := by
  simp only [phaseValue,Int.cast_add,Int.cast_sum,Int.cast_min,Int.cast_sub,Int.cast_zero,
    gridValue_cast,ComputedBackground.phaseValue,ComputedBackground.delta]

theorem fanTwice_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) :
    (fanTwice ys ts rs (ComputedBackground.fans ys ts rs):ℚ)=2*ComputedBackground.fanValue ys ts rs := by
  simp only [fanTwice,Int.cast_sum,atom_cast,ComputedBackground.fanValue]
  ring

theorem coreUnary_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Bool) (e : Inner O) (c : Bool) :
    (coreUnary ys ts rs site tau e c:ℚ)=ComputedCore.unary ys ts rs site tau e c := by
  simp only [coreUnary,Int.cast_add,Int.cast_sum,Int.cast_ite,Int.cast_zero,atom_cast,
    ComputedCore.unary,ComputedCore.paletteCost,ComputedCore.fanUnary]

theorem coreTwice_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Bool) :
    (coreTwice ys ts rs site tau:ℚ)=2*ComputedCore.baseFloor ys ts rs site tau := by
  simp only [coreTwice,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,Int.cast_ite,
    Int.cast_zero,Int.cast_min,atom_cast,coreUnary_cast,ComputedCore.baseFloor,
    ComputedCore.baseline,ComputedCore.fanUnary]
  ring

theorem knownFour_cast (n : ℕ) : (knownFour n:ℚ)=4*knownZ n := by
  simp only [knownFour,knownZ,Int.cast_mul,Int.cast_natCast]
  ring

/-- Exact denominator-clearing identity for the real baseline expression
used in the final reduction; no integrality or baseline bound is assumed. -/
theorem baselineFour_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) :
    (baselineFour ys ts rs site D:ℚ)=4*ActualReductionValue.baseline ys ts rs site D := by
  simp only [baselineFour,baselineFourWith,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    phaseValue_cast,fanTwice_cast,knownFour_cast,coreTwice_cast,
    ActualReductionValue.baseline,ComputedBackground.background]
  ring

theorem baselineFourWith_cast (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Bool) (D : ℕ)
    (ht : ∀t,tau t=ComputedBackground.fans ys ts rs t) :
    (baselineFourWith ys ts rs site tau D:ℚ)=4*ActualReductionValue.baseline ys ts rs site D := by
  have he : tau=ComputedBackground.fans ys ts rs := funext ht
  rw [he]
  exact baselineFour_cast ys ts rs site D

/-- The final threshold is computed with one signed integer division by the
positive constant four. This includes arbitrarily large positive/negative k. -/
def outputThreshold (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D q H m : ℕ) (k : ℤ) : ℤ :=
  (baselineFour ys ts rs site D+4*((q:ℤ)^2*(H:ℤ)^16)*((m:ℤ)-k)+(q:ℤ)^2*(H:ℤ)^16)/4

theorem outputThreshold_eq (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D q H m : ℕ) (k : ℤ) :
    outputThreshold ys ts rs site D q H m k=
      ⌊ActualReductionValue.baseline ys ts rs site D+
        (q:ℚ)^2*(H:ℚ)^16*((m:ℚ)-k)+(q:ℚ)^2*(H:ℚ)^16/4⌋ := by
  let z : ℤ := baselineFour ys ts rs site D+4*((q:ℤ)^2*(H:ℤ)^16)*((m:ℤ)-k)+(q:ℤ)^2*(H:ℤ)^16
  have he : (z:ℚ)/4=ActualReductionValue.baseline ys ts rs site D+
      (q:ℚ)^2*(H:ℚ)^16*((m:ℚ)-k)+(q:ℚ)^2*(H:ℚ)^16/4 := by
    dsimp [z]
    push_cast
    rw [baselineFour_cast]
    ring
  rw [←he]
  change z/4=⌊(z:ℚ)/(4:ℕ)⌋
  rw [Int.floor_div_natCast,Int.floor_intCast]
  rfl

theorem baselineFour_natAbs_le (N D : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (hD : D≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S) :
    (baselineFour ys ts rs site D).natAbs≤64*N^6 := by
  have hb := ThresholdEncoding.baseline_abs_le N D hN hO hB hP hD ys ts rs site
  have he := baselineFour_cast ys ts rs site D
  have hh : |(baselineFour ys ts rs site D:ℚ)|≤64*(N:ℚ)^6 := by
    rw [he,abs_mul]
    norm_num
    linarith
  rw [←Int.cast_abs,←Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem outputThreshold_natAbs_le (N D q H m : ℕ) (k : ℤ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (hD : D≤N) (hq : q≤N) (hH : H≤N) (hm : m≤N^2)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S) :
    (outputThreshold ys ts rs site D q H m k).natAbs≤32*N^20*(k.natAbs+1) := by
  rw [outputThreshold_eq]
  exact ThresholdEncoding.threshold_natAbs_le N D q H m k hN hO hB hP hD hq hH hm ys ts rs site

open Q4.Candidate.ConstructionResources

def gridRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Bool) : Run ℤ :=
  let unary := pairSumRun B O (fun x => pairSumRun B P (fun t =>
    let color := tau t
    ⟨atom ys ts rs (.inl x) (T t) (xi x) color.value,color.steps+1⟩))
  let mono := pairSumRun B O (fun x => pairSumRun B O (fun y =>
    ⟨if (x.1<y.1 ∧ x.2<y.2) ∧ xi x=xi y then 1 else 0,1⟩))
  ⟨unary.value+mono.value,unary.steps+mono.steps+1⟩
def phaseRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) : Run ℤ :=
  let initial := gridRun ys ts rs tau ComputedBackground.canonical
  let corrections := pairSumRun B O (fun v =>
    let flipped := gridRun ys ts rs tau (Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v)
    ⟨min 0 (flipped.value-initial.value),flipped.steps+2⟩)
  ⟨initial.value+corrections.value,initial.steps+corrections.steps+1⟩
def fanRun {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) : Run ℤ :=
  let pairs := pairSumRun B P (fun t => pairSumRun B P (fun u =>
    let ct := tau t
    let cu := tau u
    ⟨atom ys ts rs (T t) (T u) ct.value cu.value,ct.steps+cu.steps+1⟩))
  ⟨pairs.value,pairs.steps⟩
def unaryRun {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool) : Run ℤ :=
  let pal := innerSumRun O (fun f => ⟨if ComputedCore.chosen site f then
    atom ys ts rs (C e) (C f) c (paletteBit site f) else 0,1⟩)
  let fan := pairSumRun B P (fun t =>
    let ct := tau t
    ⟨atom ys ts rs (C e) (T t) c ct.value,ct.steps+1⟩)
  ⟨pal.value+fan.value,pal.steps+fan.steps+1⟩
def coreRun {O B P S : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) : Run ℤ :=
  let pp := innerSumRun O (fun e => innerSumRun O (fun f =>
    ⟨if ComputedCore.chosen site e && ComputedCore.chosen site f then
      atom ys ts rs (C e) (C f) (paletteBit site e) (paletteBit site f) else 0,1⟩))
  let pf := innerSumRun O (fun e => pairSumRun B P (fun t =>
    let ct := tau t
    ⟨if ComputedCore.chosen site e then atom ys ts rs (C e) (T t)
      (paletteBit site e) ct.value else 0,ct.steps+1⟩))
  let free := innerSumRun O (fun e =>
    let lo := unaryRun ys ts rs site tau e false
    let hi := unaryRun ys ts rs site tau e true
    ⟨if ComputedCore.chosen site e then 0 else min lo.value hi.value,lo.steps+hi.steps+2⟩)
  ⟨pp.value+2*pf.value+2*free.value,pp.steps+pf.steps+free.steps+4⟩

def fourRun (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) : Run ℤ :=
  let cache := fanTableRun ys ts rs
  let tau := fanReadRun cache.value
  let phase := phaseRun ys ts rs tau
  let fan := fanRun ys ts rs tau
  let core := coreRun ys ts rs site tau
  ⟨4*phase.value+2*fan.value+knownFour B+2*core.value+knownFour D,
    cache.steps+phase.steps+fan.steps+core.steps+9⟩

theorem gridRun_value (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Bool) :
    (gridRun ys ts rs tau xi).value=gridValue ys ts rs (fun t => (tau t).value) xi := by
  simp only [gridRun,pairSumRun_value,gridValue,Fintype.sum_prod_type]

theorem phaseRun_value (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) :
    (phaseRun ys ts rs tau).value=phaseValue ys ts rs (fun t => (tau t).value) := by
  simp only [phaseRun,pairSumRun_value,gridRun_value,phaseValue]

theorem fanRun_value (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) :
    (fanRun ys ts rs tau).value=fanTwice ys ts rs (fun t => (tau t).value) := by
  simp only [fanRun,pairSumRun_value,fanTwice]

theorem unaryRun_value (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool) :
    (unaryRun ys ts rs site tau e c).value=coreUnary ys ts rs site (fun t => (tau t).value) e c := by
  simp only [unaryRun,innerSumRun_value,pairSumRun_value,coreUnary]

theorem coreRun_value (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) :
    (coreRun ys ts rs site tau).value=coreTwice ys ts rs site (fun t => (tau t).value) := by
  simp only [coreRun,innerSumRun_value,pairSumRun_value,unaryRun_value,coreTwice]
  congr 2
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : ComputedCore.chosen site e <;> simp [h]

theorem fourRun_value (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) : (fourRun ys ts rs site D).value=baselineFour ys ts rs site D := by
  simp only [fourRun,phaseRun_value,fanRun_value,coreRun_value,fanReadRun_value,
    baselineFour,baselineFourWith]

private theorem gridRun_steps (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Bool) :
    (gridRun ys ts rs tau xi).steps=(gridValueRun ys ts rs tau xi).steps := by
  simp only [gridRun,gridValueRun,pairSumRun,sumRun_steps]

private theorem phaseRun_steps (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) :
    (phaseRun ys ts rs tau).steps=(phaseValueRun ys ts rs tau).steps := by
  simp only [phaseRun,phaseValueRun,pairSumRun,sumRun_steps,gridRun_steps]

private theorem fanRun_steps (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Run Bool) :
    (fanRun ys ts rs tau).steps+1=(fanValueRun ys ts rs tau).steps := by
  simp only [fanRun,fanValueRun,pairSumRun,sumRun_steps]

private theorem run_dite_steps {α : Type*} (p : Prop) [Decidable p]
    (f : p→Run α) (g : ¬p→Run α) :
    (if h:p then f h else g h).steps=(if h:p then (f h).steps else (g h).steps) := by
  split <;> rfl

private theorem unaryRun_steps (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool) :
    (unaryRun ys ts rs site tau e c).steps=(coreUnaryRun ys ts rs site tau e c).steps := by
  simp [unaryRun,coreUnaryRun,innerSumRun,pairSumRun,sumRun_steps,run_dite_steps]

private theorem coreRun_steps (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Run Bool) :
    (coreRun ys ts rs site tau).steps=(coreBaseRun ys ts rs site tau).steps+1 := by
  simp only [coreRun,coreBaseRun,innerSumRun,pairSumRun,sumRun_steps,run_dite_steps,unaryRun_steps]

theorem fourRun_steps (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D : ℕ) :
    (fourRun ys ts rs site D).steps=(ConstructionResources.baselineRun ys ts rs site D).steps+3 := by
  simp only [fourRun,ConstructionResources.baselineRun,phaseRun_steps,coreRun_steps]
  have hf := fanRun_steps ys ts rs (fanReadRun (fanTableRun ys ts rs).value)
  omega

/-- Counted integer baseline evaluation inherits the proved loop bound; only
three extra fixed arithmetic events are needed after clearing denominators. -/
theorem fourRun_polynomial (N : ℕ) (hN : 1≤N) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S) (D : ℕ) :
    (fourRun ys ts rs site D).steps≤259*N^8 := by
  rw [fourRun_steps]
  have hh := baselineRun_polynomial N hN hO hB hP ys ts rs site D
  nlinarith [Nat.one_le_pow 8 N hN]

/-- Linear exponentiation with an explicit multiplication counter. Only
exponents two and sixteen are used by the threshold constructor. -/
def powerRun (z : ℤ) : ℕ→Run ℤ
  | 0 => ⟨1,1⟩
  | n+1 => let previous := powerRun z n; ⟨previous.value*z,previous.steps+1⟩

theorem powerRun_value (z : ℤ) (n : ℕ) : (powerRun z n).value=z^n := by
  induction n with
  | zero => simp [powerRun]
  | succ n ih => simp only [powerRun,ih,pow_succ]

theorem powerRun_steps (z : ℤ) (n : ℕ) : (powerRun z n).steps=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powerRun,ih]

/-- The whole arithmetic output stage, including the previously counted
integer baseline and the explicit powers, multiplication, and signed /4. -/
def outputRun (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D q H m : ℕ) (k : ℤ) : Run ℤ :=
  let baseline := fourRun ys ts rs site D
  let qs := powerRun q 2
  let hs := powerRun H 16
  let delta := qs.value*hs.value
  ⟨(baseline.value+4*delta*((m:ℤ)-k)+delta)/4,baseline.steps+qs.steps+hs.steps+7⟩

theorem outputRun_value (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (D q H m : ℕ) (k : ℤ) :
    (outputRun ys ts rs site D q H m k).value=outputThreshold ys ts rs site D q H m k := by
  simp only [outputRun,fourRun_value,powerRun_value,outputThreshold]

theorem outputRun_polynomial (N : ℕ) (hN : 1≤N) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S)
    (D q H m : ℕ) (k : ℤ) : (outputRun ys ts rs site D q H m k).steps≤286*N^8 := by
  have hh := fourRun_polynomial N hN hO hB hP ys ts rs site D
  simp only [outputRun,powerRun_steps]
  nlinarith [Nat.one_le_pow 8 N hN]

#print axioms outputRun_value
#print axioms outputRun_polynomial

#print axioms fourRun_value
#print axioms fourRun_steps
#print axioms fourRun_polynomial

#print axioms atom_cast
#print axioms gridValue_cast
#print axioms phaseValue_cast
#print axioms fanTwice_cast
#print axioms coreUnary_cast
#print axioms coreTwice_cast
#print axioms knownFour_cast
#print axioms baselineFour_cast
#print axioms baselineFourWith_cast
#print axioms outputThreshold_eq
#print axioms baselineFour_natAbs_le
#print axioms outputThreshold_natAbs_le

end Q4.Candidate.ConstructionResourcesInteger
