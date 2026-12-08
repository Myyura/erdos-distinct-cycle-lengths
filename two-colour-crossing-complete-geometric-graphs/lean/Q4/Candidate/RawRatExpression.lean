import Q4.Candidate.RawRationalArithmetic

/-! A closed rational expression interpreter over a finite binary-word input
list. Every arithmetic node invokes the proved bit-list algorithm; input
reads are recursive list traversals. Bounds concern the actual unreduced
representation, not a reduced rational surrogate. -/
namespace Q4.Candidate.RawRatExpression
open Q4.Candidate.BinaryWordArithmetic

inductive Op where
  | add | sub | mul | div | min | nz
  deriving DecidableEq, Repr

def Op.run : Op → RawRat → RawRat → Run RawRat
  | .add => rawAdd
  | .sub => rawSub
  | .mul => rawMul
  | .div => rawDiv
  | .min => rawMin
  | .nz => rawNonzero

def Op.eval : Op → ℚ → ℚ → ℚ
  | .add => (·+·)
  | .sub => (·-·)
  | .mul => (·*·)
  | .div => (·/·)
  | .min => Min.min
  | .nz => fun a b => if a=0 then b else a

def Op.budget : Op → ℕ → ℕ → ℕ
  | .add,L,M => L+M+1
  | .sub,L,M => L+M+1
  | .mul,L,M => L+M
  | .div,L,M => L+M
  | .min,L,M => max L M
  | .nz,L,M => max L M

theorem Op.correct (op : Op) (x y : RawRat) (hx : x.Valid) (hy : y.Valid) :
    (op.run x y).result.decode=op.eval x.decode y.decode := by
  cases op
  · exact rawAdd_decode x y hx hy
  · exact rawSub_decode x y hx hy
  · exact rawMul_decode x y
  · exact rawDiv_decode x y
  · exact rawMin_decode x y hx hy
  · exact rawNonzero_decode x y hx

theorem Op.valid (op : Op) (x y : RawRat) (hx : x.Valid) (hy : y.Valid) : (op.run x y).result.Valid := by
  cases op
  · exact rawAdd_valid x y hx hy
  · exact rawSub_valid x y hx hy
  · exact rawMul_valid x y hx hy
  · exact rawDiv_valid x y hx
  · exact rawMin_valid x y hx hy
  · exact rawNonzero_valid x y hx hy

theorem Op.width (op : Op) (x y : RawRat) (hx : x.Valid) :
    (op.run x y).result.width≤op.budget x.width y.width := by
  cases op
  · exact rawAdd_width x y
  · exact rawSub_width x y
  · exact rawMul_width x y
  · exact rawDiv_width x y (x.one_le_width hx)
  · exact rawMin_width x y
  · exact rawNonzero_width x y

theorem Op.steps (op : Op) (x y : RawRat) :
    (op.run x y).steps≤1001*(x.width+y.width+1)^2 := by
  cases op
  · exact (rawAdd_steps x y).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (rawSub_steps x y).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (rawMul_steps x y).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (rawDiv_steps x y).trans (Nat.mul_le_mul_right _ (by omega))
  · exact rawMin_steps x y
  · exact rawNonzero_steps x y

theorem Op.budget_mono (op : Op) {L M A B : ℕ} (ha : L≤A) (hb : M≤B) :
    op.budget L M≤op.budget A B := by cases op <;> simp only [Op.budget] <;> omega

theorem Op.budget_left (op : Op) (L M : ℕ) : L≤op.budget L M := by
  cases op <;> simp only [Op.budget] <;> omega

theorem Op.budget_right (op : Op) (L M : ℕ) : M≤op.budget L M := by
  cases op <;> simp only [Op.budget] <;> omega

theorem Op.budget_sum (op : Op) (L M : ℕ) : L+M≤2*op.budget L M := by
  cases op <;> simp only [Op.budget] <;> omega

inductive Expr where
  | input : ℕ → Expr
  | zero | one
  | neg : Expr → Expr
  | app : Op → Expr → Expr → Expr
  deriving Repr

def read : List RawRat → ℕ → Run RawRat
  | [],_ => ⟨rawZero,1⟩
  | a::_,0 => ⟨a,1⟩
  | _::as,i+1 => let r := read as i; ⟨r.result,r.steps+1⟩

theorem read_result (xs : List RawRat) (i : ℕ) : (read xs i).result=(xs[i]?).getD rawZero := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons a as ih => cases i <;> simp [read,ih]

theorem read_valid (xs : List RawRat) (i : ℕ) (h : ∀x∈xs,x.Valid) : (read xs i).result.Valid := by
  induction xs generalizing i with
  | nil => exact rawZero_valid
  | cons a as ih =>
    cases i
    · exact h a (by simp)
    · exact ih _ (fun x hx => h x (by simp [hx]))

theorem read_width (xs : List RawRat) (i L : ℕ) (hL : 1≤L) (h : ∀x∈xs,x.width≤L) :
    (read xs i).result.width≤L := by
  induction xs generalizing i with
  | nil => exact hL
  | cons a as ih =>
    cases i
    · exact h a (by simp)
    · exact ih _ (fun x hx => h x (by simp [hx]))

theorem read_steps (xs : List RawRat) (i : ℕ) : (read xs i).steps≤xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons a as ih =>
    cases i with
    | zero => simp [read]
    | succ i => simp only [read,List.length_cons]; have hh := ih i; omega

def eval (xs : List RawRat) : Expr → Run RawRat
  | .input i => read xs i
  | .zero => ⟨rawZero,1⟩
  | .one => ⟨rawOne,1⟩
  | .neg a => let r := eval xs a; ⟨rawNeg r.result,r.steps+1⟩
  | .app op a b =>
    let x := eval xs a
    let y := eval xs b
    let r := op.run x.result y.result
    ⟨r.result,x.steps+y.steps+r.steps+1⟩

def semantics (xs : List RawRat) : Expr → ℚ
  | .input i => ((xs[i]?).getD rawZero).decode
  | .zero => 0
  | .one => 1
  | .neg a => -semantics xs a
  | .app op a b => op.eval (semantics xs a) (semantics xs b)

def budget (L : ℕ) : Expr → ℕ
  | .input _ => L
  | .zero => 1
  | .one => 1
  | .neg a => budget L a
  | .app op a b => op.budget (budget L a) (budget L b)

def nodes : Expr → ℕ
  | .input _ => 1
  | .zero => 1
  | .one => 1
  | .neg a => nodes a+1
  | .app _ a b => nodes a+nodes b+1

theorem eval_valid (xs : List RawRat) (h : ∀x∈xs,x.Valid) (e : Expr) : (eval xs e).result.Valid := by
  induction e with
  | input i => exact read_valid xs i h
  | zero => exact rawZero_valid
  | one => exact rawOne_valid
  | neg a ih => exact rawNeg_valid _ ih
  | app op a b ha hb => exact op.valid _ _ ha hb

theorem eval_correct (xs : List RawRat) (h : ∀x∈xs,x.Valid) (e : Expr) :
    (eval xs e).result.decode=semantics xs e := by
  induction e with
  | input i => exact congrArg RawRat.decode (read_result xs i)
  | zero => exact rawZero_decode
  | one => exact rawOne_decode
  | neg a ih => simp only [eval,semantics,rawNeg_decode,ih]
  | app op a b ha hb =>
    exact (op.correct _ _ (eval_valid xs h a) (eval_valid xs h b)).trans (by rw [ha,hb]; rfl)

theorem eval_width (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) (e : Expr) :
    (eval xs e).result.width≤budget L e := by
  induction e with
  | input i => exact read_width xs i L hL hw
  | zero => exact le_of_eq rawZero_width
  | one => exact le_of_eq rawOne_width
  | neg a ih => exact ih
  | app op a b ha hb => exact (op.width _ _ (eval_valid xs hv a)).trans (op.budget_mono ha hb)

theorem budget_pos (L : ℕ) (hL : 1≤L) (e : Expr) : 1≤budget L e := by
  induction e with
  | input i => exact hL
  | zero => rfl
  | one => rfl
  | neg a ih => exact ih
  | app op a b ha hb => exact ha.trans (op.budget_left _ _)

theorem eval_steps (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) (e : Expr) :
    (eval xs e).steps≤5000*nodes e*(xs.length+budget L e+1)^2 := by
  induction e with
  | input i =>
    have hh := read_steps xs i
    simp only [eval,nodes,budget]
    nlinarith [Nat.zero_le xs.length]
  | zero => simp only [eval,nodes,budget]; nlinarith [Nat.zero_le xs.length]
  | one => simp only [eval,nodes,budget]; nlinarith [Nat.zero_le xs.length]
  | neg a ih =>
    simp only [eval,nodes,budget]
    nlinarith [Nat.zero_le xs.length,Nat.zero_le (budget L a),Nat.zero_le (nodes a)]
  | app op a b ha hb =>
    let B := op.budget (budget L a) (budget L b)
    have hba : budget L a≤B := op.budget_left _ _
    have hbb : budget L b≤B := op.budget_right _ _
    have hsum : budget L a+budget L b≤2*B := op.budget_sum _ _
    have hwa := eval_width xs L hL hv hw a
    have hwb := eval_width xs L hL hv hw b
    have hc := op.steps (eval xs a).result (eval xs b).result
    have ha' : (eval xs a).steps≤5000*nodes a*(xs.length+B+1)^2 := ha.trans (by gcongr)
    have hb' : (eval xs b).steps≤5000*nodes b*(xs.length+B+1)^2 := hb.trans (by gcongr)
    have hc' : (op.run (eval xs a).result (eval xs b).result).steps≤4004*(xs.length+B+1)^2 := by
      apply hc.trans
      calc
        1001*((eval xs a).result.width+(eval xs b).result.width+1)^2 ≤
            1001*(2*(xs.length+B+1))^2 := by gcongr; omega
        _ = 4004*(xs.length+B+1)^2 := by ring
    change (eval xs a).steps+(eval xs b).steps+(op.run (eval xs a).result (eval xs b).result).steps+1≤
      5000*(nodes a+nodes b+1)*(xs.length+B+1)^2
    nlinarith [Nat.zero_le xs.length,Nat.zero_le B]

def trace (xs : List RawRat) : Expr → List RawRat
  | .input i => [(eval xs (.input i)).result]
  | .zero => [rawZero]
  | .one => [rawOne]
  | .neg a => trace xs a++[(eval xs (.neg a)).result]
  | .app op a b => trace xs a++trace xs b++[(eval xs (.app op a b)).result]

theorem trace_width (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) (e : Expr) :
    ∀x∈trace xs e,x.width≤budget L e := by
  induction e with
  | input i => intro x hx; have he := List.mem_singleton.mp hx; subst x; exact eval_width xs L hL hv hw _
  | zero => intro x hx; have he := List.mem_singleton.mp hx; subst x; exact le_of_eq rawZero_width
  | one => intro x hx; have he := List.mem_singleton.mp hx; subst x; exact le_of_eq rawOne_width
  | neg a ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ih x hx
    · have he := List.mem_singleton.mp hx; subst x; exact eval_width xs L hL hv hw _
  | app op a b ha hb =>
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · rcases List.mem_append.mp hx with hx|hx
      · exact (ha x hx).trans (op.budget_left _ _)
      · exact (hb x hx).trans (op.budget_right _ _)
    · have he := List.mem_singleton.mp hx; subst x; exact eval_width xs L hL hv hw _

def sumExpr : List Expr → Expr
  | [] => .zero
  | e::es => .app .add e (sumExpr es)

def minExpr (seed : Expr) : List Expr → Expr
  | [] => seed
  | e::es => .app .min e (minExpr seed es)

theorem sumExpr_semantics (xs : List RawRat) (es : List Expr) :
    semantics xs (sumExpr es)=(es.map (semantics xs)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [sumExpr,semantics,Op.eval,List.map_cons,List.sum_cons,ih]

theorem minExpr_semantics (xs : List RawRat) (seed : Expr) (es : List Expr) :
    semantics xs (minExpr seed es)=(es.map (semantics xs)).foldr Min.min (semantics xs seed) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [minExpr,semantics,Op.eval,List.map_cons,List.foldr_cons,ih]

theorem sumExpr_budget (B K : ℕ) (es : List Expr) (h : ∀e∈es,budget B e≤K) :
    budget B (sumExpr es)≤es.length*(K+1)+1 := by
  induction es with
  | nil => simp [sumExpr,budget]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [sumExpr,budget,Op.budget,List.length_cons]
    nlinarith

theorem minExpr_budget (B K : ℕ) (seed : Expr) (es : List Expr)
    (hs : budget B seed≤K) (h : ∀e∈es,budget B e≤K) : budget B (minExpr seed es)≤K := by
  induction es with
  | nil => exact hs
  | cons e es ih =>
    exact max_le (h e (by simp)) (ih (fun f hf => h f (by simp [hf])))

theorem sumExpr_nodes (T : ℕ) (es : List Expr) (h : ∀e∈es,nodes e≤T) :
    nodes (sumExpr es)≤es.length*(T+1)+1 := by
  induction es with
  | nil => simp [sumExpr,nodes]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [sumExpr,nodes,List.length_cons]
    nlinarith

theorem minExpr_nodes (T : ℕ) (seed : Expr) (es : List Expr) (h : ∀e∈es,nodes e≤T) :
    nodes (minExpr seed es)≤es.length*(T+1)+nodes seed := by
  induction es with
  | nil => simp [minExpr]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [minExpr,nodes,List.length_cons]
    nlinarith

/-- Every finite-sum prefix has a linear actual representation budget and a
polynomial bound on the bit-list interpreter, including input-list reads. -/
theorem sum_prefix_resources (xs : List RawRat) (B K T : ℕ) (hB : 1≤B)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤B) (es : List Expr)
    (he : ∀e∈es,budget B e≤K) (hn : ∀e∈es,nodes e≤T) (k : ℕ) :
    (eval xs (sumExpr (es.take k))).result.width≤es.length*(K+1)+1 ∧
    (eval xs (sumExpr (es.take k))).steps≤
      5000*(es.length*(T+1)+1)*(xs.length+(es.length*(K+1)+1)+1)^2 := by
  have hl := List.length_take_le' k es
  have hb := sumExpr_budget B K (es.take k) (fun e he' => he e (List.mem_of_mem_take he'))
  have hnn := sumExpr_nodes T (es.take k) (fun e he' => hn e (List.mem_of_mem_take he'))
  have hb' : budget B (sumExpr (es.take k))≤es.length*(K+1)+1 := hb.trans (by gcongr)
  have hn' : nodes (sumExpr (es.take k))≤es.length*(T+1)+1 := hnn.trans (by gcongr)
  refine ⟨(eval_width xs B hB hv hw _).trans hb',?_⟩
  exact (eval_steps xs B hB hv hw _).trans (by gcongr)

theorem min_prefix_resources (xs : List RawRat) (B K T : ℕ) (hB : 1≤B)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤B) (seed : Expr) (es : List Expr)
    (hs : budget B seed≤K) (he : ∀e∈es,budget B e≤K) (hn : ∀e∈es,nodes e≤T) (k : ℕ) :
    (eval xs (minExpr seed (es.take k))).result.width≤K ∧
    (eval xs (minExpr seed (es.take k))).steps≤
      5000*(es.length*(T+1)+nodes seed)*(xs.length+K+1)^2 := by
  have hl := List.length_take_le' k es
  have hb := minExpr_budget B K seed (es.take k) hs (fun e he' => he e (List.mem_of_mem_take he'))
  have hnn := minExpr_nodes T seed (es.take k) (fun e he' => hn e (List.mem_of_mem_take he'))
  have hn' : nodes (minExpr seed (es.take k))≤es.length*(T+1)+nodes seed := hnn.trans (by gcongr)
  refine ⟨(eval_width xs B hB hv hw _).trans hb,?_⟩
  exact (eval_steps xs B hB hv hw _).trans (by gcongr)

def orientationCode : Expr :=
  .app .sub (.app .mul (.app .sub (.input 2) (.input 0)) (.app .sub (.input 5) (.input 1)))
    (.app .mul (.app .sub (.input 3) (.input 1)) (.app .sub (.input 4) (.input 0)))

theorem orientationCode_semantics (a b c d e f : RawRat) :
    semantics [a,b,c,d,e,f] orientationCode =
      Q4.Candidate.ConvexSeparation.orient (a.decode,b.decode) (c.decode,d.decode) (e.decode,f.decode) := rfl

theorem orientationCode_budget (L : ℕ) : budget L orientationCode=8*L+5 := by
  simp only [orientationCode,budget,Op.budget]
  omega

theorem orientationCode_nodes : nodes orientationCode=15 := rfl

#print axioms Op.correct
#print axioms Op.valid
#print axioms Op.width
#print axioms Op.steps
#print axioms Op.budget_mono
#print axioms Op.budget_left
#print axioms Op.budget_right
#print axioms Op.budget_sum
#print axioms read_result
#print axioms read_valid
#print axioms read_width
#print axioms read_steps
#print axioms eval_valid
#print axioms eval_correct
#print axioms eval_width
#print axioms budget_pos
#print axioms eval_steps
#print axioms trace_width
#print axioms sumExpr_semantics
#print axioms minExpr_semantics
#print axioms sumExpr_budget
#print axioms minExpr_budget
#print axioms sumExpr_nodes
#print axioms minExpr_nodes
#print axioms sum_prefix_resources
#print axioms min_prefix_resources
#print axioms orientationCode_semantics
#print axioms orientationCode_budget
#print axioms orientationCode_nodes

end Q4.Candidate.RawRatExpression
