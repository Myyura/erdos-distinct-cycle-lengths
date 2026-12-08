import Q4.Candidate.GeometryExpression
import Q4.Candidate.ConstructionResourcesInteger

/-! The threshold tail is a fixed closed expression evaluated by actual
binary-word arithmetic, followed by proved signed binary long division.
The baseline word is supplied by the separately counted baseline evaluator.
Negative target values k are permitted without any clipping. -/
namespace Q4.Candidate.ConstructionBitBaselineThreshold
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.ConvexSeparation Q4.Candidate.GeometryExpression
set_option maxHeartbeats 2000000

/-- Normalize a difference-of-words integer and attach denominator one. -/
def integerRaw (z : SignedWord) : Run RawRat :=
  let s := normalizeSigned z
  ⟨⟨s.result.negative,s.result.digits,[true]⟩,s.steps+2⟩

theorem integerRaw_valid (z : SignedWord) : (integerRaw z).result.Valid := by
  norm_num [integerRaw,RawRat.Valid,value,bit]

theorem integerRaw_decode (z : SignedWord) : (integerRaw z).result.decode=(z.decode:ℚ) := by
  have h := normalizeSigned_decode z
  change (((normalizeSigned z).result.decode:ℤ):ℚ)/(value [true]:ℚ)=(z.decode:ℚ)
  rw [h]
  norm_num [value,bit]

theorem integerRaw_width (z : SignedWord) : (integerRaw z).result.width≤max z.width 1 := by
  have hh := normalizeSigned_length z
  simp only [integerRaw,RawRat.width,List.length_cons,List.length_nil]
  apply max_le _ (le_max_right _ _)
  exact hh.trans ((max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (le_max_left _ _))

theorem integerRaw_steps (z : SignedWord) : (integerRaw z).steps≤30*z.width+12 := by
  have hh := normalizeSigned_steps z
  simp only [integerRaw]
  omega

def powerCode (e : Expr) : ℕ → Expr
  | 0 => .one
  | n+1 => .app .mul (powerCode e n) e

def fourCode : Expr := .app .add (.app .add .one .one) (.app .add .one .one)

def deltaCode : Expr := .app .mul (powerCode (.input 1) 2) (powerCode (.input 2) 16)

def numeratorCode : Expr := .app .add
  (.app .add (.input 0) (.app .mul (.app .mul fourCode deltaCode) (.app .sub (.input 3) (.input 4))))
  deltaCode

def thresholdCode : Expr := .app .div numeratorCode fourCode

theorem powerCode_semantics (xs : List RawRat) (e : Expr) (n : ℕ) :
    semantics xs (powerCode e n)=(semantics xs e)^n := by
  induction n with
  | zero => simp [powerCode,semantics]
  | succ n ih => simp [powerCode,semantics,Op.eval,ih,pow_succ]

theorem powerCode_budget (L : ℕ) (e : Expr) (n : ℕ) :
    budget L (powerCode e n)=n*budget L e+1 := by
  induction n with
  | zero => simp [powerCode,budget]
  | succ n ih => simp only [powerCode,budget,Op.budget,ih]; nlinarith

theorem powerCode_nodes (e : Expr) (n : ℕ) : nodes (powerCode e n)=n*(nodes e+1)+1 := by
  induction n with
  | zero => simp [powerCode,nodes]
  | succ n ih => simp only [powerCode,nodes,ih]; nlinarith

def thresholdEnv (b4 : SignedWord) (q H m : Word) (k : SignedWord) : Run (List RawRat) :=
  let b := integerRaw b4
  let t := integerRaw k
  ⟨[b.result,naturalRaw q,naturalRaw H,naturalRaw m,t.result],b.steps+t.steps+10⟩

theorem thresholdEnv_valid (b4 : SignedWord) (q H m : Word) (k : SignedWord) :
    ∀x∈(thresholdEnv b4 q H m k).result,x.Valid := by
  intro x hx
  simp only [thresholdEnv,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact integerRaw_valid b4
  · exact naturalRaw_valid q
  · exact naturalRaw_valid H
  · exact naturalRaw_valid m
  · exact integerRaw_valid k

theorem thresholdEnv_width (b4 : SignedWord) (q H m : Word) (k : SignedWord) (L : ℕ)
    (hL : 1≤L) (hb : b4.width≤L) (hq : q.length≤L) (hH : H.length≤L)
    (hm : m.length≤L) (hk : k.width≤L) : ∀x∈(thresholdEnv b4 q H m k).result,x.width≤L := by
  intro x hx
  simp only [thresholdEnv,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (integerRaw_width b4).trans (max_le hb hL)
  · exact max_le hq hL
  · exact max_le hH hL
  · exact max_le hm hL
  · exact (integerRaw_width k).trans (max_le hk hL)

theorem thresholdCode_semantics (b4 : SignedWord) (q H m : Word) (k : SignedWord) :
    semantics (thresholdEnv b4 q H m k).result thresholdCode=
      ((b4.decode:ℚ)+4*((value q:ℚ)^2*(value H:ℚ)^16)*((value m:ℚ)-(k.decode:ℚ))+
        (value q:ℚ)^2*(value H:ℚ)^16)/4 := by
  norm_num [thresholdCode,numeratorCode,deltaCode,powerCode_semantics,fourCode,semantics,Op.eval,
    thresholdEnv,integerRaw_decode,naturalRaw_decode]

theorem thresholdCode_budget (L : ℕ) : budget L thresholdCode=39*L+21 := by
  simp only [thresholdCode,numeratorCode,deltaCode,fourCode,budget,Op.budget,powerCode_budget]
  omega

theorem thresholdCode_nodes : nodes thresholdCode=101 := by
  norm_num [thresholdCode,numeratorCode,deltaCode,fourCode,nodes,powerCode_nodes]

/-- All arithmetic is performed by the closed raw-rational expression and
binary long division; no native Int.div or rational floor occurs in code. -/
def thresholdRun (b4 : SignedWord) (q H m : Word) (k : SignedWord) : Run SignedWord :=
  let env := thresholdEnv b4 q H m k
  let z := eval env.result thresholdCode
  let floor := roundDivide (signedMagnitude z.result.negative z.result.numerator) z.result.denominator
  ⟨floor.result.1,env.steps+z.steps+floor.steps+1⟩

theorem signedMagnitude_num (x : RawRat) : (signedMagnitude x.negative x.numerator).decode=x.num := by
  simp [signedMagnitude_decode,RawRat.num]

theorem signedMagnitude_width (s : Bool) (w : Word) : (signedMagnitude s w).width=w.length := by
  cases s <;> simp [signedMagnitude,SignedWord.width]

theorem thresholdRun_decode (b4 : SignedWord) (q H m : Word) (k : SignedWord) :
    (thresholdRun b4 q H m k).result.decode=
      (b4.decode+4*((value q:ℤ)^2*(value H:ℤ)^16)*((value m:ℤ)-k.decode)+
        (value q:ℤ)^2*(value H:ℤ)^16)/4 := by
  have hv := eval_valid (thresholdEnv b4 q H m k).result (thresholdEnv_valid b4 q H m k) thresholdCode
  have hr := (roundDivide_decode
    (signedMagnitude (eval (thresholdEnv b4 q H m k).result thresholdCode).result.negative
      (eval (thresholdEnv b4 q H m k).result thresholdCode).result.numerator)
    (eval (thresholdEnv b4 q H m k).result thresholdCode).result.denominator hv).1
  simp only [signedMagnitude_num] at hr
  change (thresholdRun b4 q H m k).result.decode=⌊(eval (thresholdEnv b4 q H m k).result thresholdCode).result.decode⌋ at hr
  rw [hr,eval_correct _ (thresholdEnv_valid b4 q H m k),thresholdCode_semantics]
  let z : ℤ := b4.decode+4*((value q:ℤ)^2*(value H:ℤ)^16)*((value m:ℤ)-k.decode)+(value q:ℤ)^2*(value H:ℤ)^16
  have he : (z:ℚ)=(b4.decode:ℚ)+4*((value q:ℚ)^2*(value H:ℚ)^16)*((value m:ℚ)-(k.decode:ℚ))+
        (value q:ℚ)^2*(value H:ℚ)^16 := by simp [z]
  rw [←he]
  change ⌊(z:ℚ)/(4:ℕ)⌋=z/4
  rw [Int.floor_div_natCast,Int.floor_intCast]
  rfl

theorem thresholdRun_resources (b4 : SignedWord) (q H m : Word) (k : SignedWord) (L : ℕ)
    (hL : 1≤L) (hb : b4.width≤L) (hq : q.length≤L) (hH : H.length≤L)
    (hm : m.length≤L) (hk : k.width≤L) :
    (thresholdRun b4 q H m k).result.width≤39*L+23 ∧
    (thresholdRun b4 q H m k).steps≤1000000*(40*L+40)^2 := by
  let env := thresholdEnv b4 q H m k
  let z := eval env.result thresholdCode
  have hv := thresholdEnv_valid b4 q H m k
  have hw := thresholdEnv_width b4 q H m k L hL hb hq hH hm hk
  have hz := eval_width env.result L hL hv hw thresholdCode
  rw [thresholdCode_budget] at hz
  change z.result.width≤39*L+21 at hz
  have hs := eval_steps env.result L hL hv hw thresholdCode
  rw [thresholdCode_budget,thresholdCode_nodes] at hs
  have hlen : env.result.length=5 := rfl
  rw [hlen] at hs
  change z.steps≤505000*(5+(39*L+21)+1)^2 at hs
  have hf := (roundDivide_width (signedMagnitude z.result.negative z.result.numerator) z.result.denominator).1
  have hc := roundDivide_steps (signedMagnitude z.result.negative z.result.numerator) z.result.denominator
  rw [signedMagnitude_width] at hf hc
  have hn := z.result.component_le
  have hb' := integerRaw_steps b4
  have hk' := integerRaw_steps k
  change (roundDivide (signedMagnitude z.result.negative z.result.numerator) z.result.denominator).result.1.width≤_ ∧
    env.steps+z.steps+(roundDivide (signedMagnitude z.result.negative z.result.numerator) z.result.denominator).steps+1≤_
  constructor
  · omega
  · have hcc : (roundDivide (signedMagnitude z.result.negative z.result.numerator) z.result.denominator).steps≤400*(78*L+43)^2 :=
      hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    simp only [env,thresholdEnv]
    nlinarith

theorem thresholdRun_outputThreshold {O B P S : ℕ}
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Q4.Candidate.ProposedPalette.Site S) (D : ℕ)
    (b4 : SignedWord) (q H m : Word) (k : SignedWord)
    (hb : b4.decode=ConstructionResourcesInteger.baselineFour ys ts rs site D) :
    (thresholdRun b4 q H m k).result.decode=
      ConstructionResourcesInteger.outputThreshold ys ts rs site D (value q) (value H) (value m) k.decode := by
  rw [thresholdRun_decode,hb]
  rfl

#print axioms integerRaw_decode
#print axioms integerRaw_width
#print axioms integerRaw_steps
#print axioms thresholdCode_semantics
#print axioms thresholdCode_budget
#print axioms thresholdCode_nodes
#print axioms thresholdRun_decode
#print axioms thresholdRun_resources
#print axioms thresholdRun_outputThreshold
end Q4.Candidate.ConstructionBitBaselineThreshold
