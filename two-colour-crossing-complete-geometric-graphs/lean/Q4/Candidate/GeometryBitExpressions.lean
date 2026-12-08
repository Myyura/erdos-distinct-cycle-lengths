import Q4.Candidate.RawRatExpression
import Q4.Candidate.ComputedGeometry

/-! Closed Boolean-word expressions for the actual geometric formulas. The
input registers hold the displayed rational parameters. No rational arithmetic
is executed by the interpreter: every node uses RawRationalArithmetic. -/
namespace Q4.Candidate.GeometryBitExpressions
open Q4.Candidate.RawRatExpression Q4.Candidate.BinaryWordArithmetic
open Q4.Candidate.ConvexSeparation Q4.Candidate.RankGap

private abbrev add := Expr.app Op.add
private abbrev sub := Expr.app Op.sub
private abbrev mul := Expr.app Op.mul
private abbrev div := Expr.app Op.div

def two : Expr := add .one .one
def four : Expr := mul two two
def eight : Expr := mul two four
def ten : Expr := add eight two
def hundred : Expr := mul ten ten
def thousand : Expr := mul hundred ten
def tenThousand : Expr := mul hundred hundred

theorem constants (xs : List RawRat) :
    semantics xs two=2 ∧ semantics xs four=4 ∧ semantics xs eight=8 ∧
    semantics xs ten=10 ∧ semantics xs hundred=100 ∧ semantics xs thousand=1000 ∧
    semantics xs tenThousand=10000 := by
  norm_num [two,four,eight,ten,hundred,thousand,tenThousand,semantics,Op.eval]

def sourceMacro (base i count : Expr) : Expr := add base (div (add i .one) (mul eight (add count .one)))
def dummy (i count : Expr) : Expr := add (Expr.neg (div .one four))
  (div (add i .one) (mul two (add count .one)))
def frameParameter (i count : Expr) : Expr := sub .one (div (mul two (add i .one)) (add count .one))
def programScale (delta width : Expr) : Expr := div (mul delta delta) (mul tenThousand (add width .one))
def cloneScale (mu delta frames : Expr) : Expr := div (mul mu (mul delta delta)) (mul thousand (add frames .one))
def clone (a tau width rank : Expr) : Expr := add a (mul tau (sub (div rank (sub width .one)) (div .one two)))
def originalX (a : Expr) : Expr := sub (Expr.neg ten) (div (mul a a) hundred)
def frameX (a : Expr) : Expr := add .one (div (mul a a) hundred)
def mix (p q t : Expr) : Expr := add (mul (sub .one t) p) (mul t q)
def ordinaryX (a mu : Expr) : Expr := mix (originalX a) .one (Expr.neg mu)
def ordinaryY (a mu : Expr) : Expr := mix a .zero (Expr.neg mu)
def chord (a b y : Expr) : Expr := sub (add (Expr.neg ten) (div (mul a b) hundred))
  (div (mul (add a b) y) hundred)
def leftHeight (a b mu : Expr) : Expr := add a (mul mu (sub b a))
def rightHeight (a b mu : Expr) : Expr := sub b (mul mu (sub b a))
def leftRankX (a b tau width mu rank : Expr) : Expr :=
  div (add (chord (clone a tau width rank) (clone b tau width .zero) (leftHeight a b mu))
    (chord (clone a tau width (add rank .one)) (clone b tau width (sub width .one)) (leftHeight a b mu))) two
def rightRankX (a b tau width mu rank : Expr) : Expr :=
  div (add (chord (clone a tau width (sub width .one)) (clone b tau width (add rank .one)) (rightHeight a b mu))
    (chord (clone a tau width .zero) (clone b tau width rank) (rightHeight a b mu))) two

theorem macro_semantics (xs : List RawRat) (a i s : Expr) :
    semantics xs (sourceMacro a i s)=semantics xs a+(semantics xs i+1)/(8*(semantics xs s+1)) := by
  simp only [sourceMacro,semantics,Op.eval,(constants xs).2.2.1]

theorem dummy_semantics (xs : List RawRat) (i d : Expr) :
    semantics xs (dummy i d)= -1/4+(semantics xs i+1)/(2*(semantics xs d+1)) := by
  simp only [dummy,semantics,Op.eval,(constants xs).1,(constants xs).2.1]
  ring

theorem frameParameter_semantics (xs : List RawRat) (i b : Expr) :
    semantics xs (frameParameter i b)=1-2*(semantics xs i+1)/(semantics xs b+1) := by
  simp only [frameParameter,semantics,Op.eval,(constants xs).1]

theorem programScale_semantics (xs : List RawRat) (d w : Expr) :
    semantics xs (programScale d w)=(semantics xs d)^2/(10000*(semantics xs w+1)) := by
  simp only [programScale,semantics,Op.eval,(constants xs).2.2.2.2.2.2,pow_two]

theorem cloneScale_semantics (xs : List RawRat) (mu d b : Expr) :
    semantics xs (cloneScale mu d b)=semantics xs mu*(semantics xs d)^2/(1000*(semantics xs b+1)) := by
  simp only [cloneScale,semantics,Op.eval,(constants xs).2.2.2.2.2.1,pow_two]

theorem clone_semantics (xs : List RawRat) (a tau w s : Expr) :
    semantics xs (clone a tau w s)=cloneAt (semantics xs a) (semantics xs tau) (semantics xs w) (semantics xs s) := by
  simp only [clone,semantics,Op.eval,(constants xs).1,cloneAt]

theorem originalX_semantics (xs : List RawRat) (a : Expr) :
    semantics xs (originalX a)=(original (semantics xs a)).1 := by
  simp only [originalX,semantics,Op.eval,(constants xs).2.2.2.1,(constants xs).2.2.2.2.1,original,pow_two]

theorem frameX_semantics (xs : List RawRat) (a : Expr) :
    semantics xs (frameX a)=(frame (semantics xs a)).1 := by
  simp only [frameX,semantics,Op.eval,(constants xs).2.2.2.2.1,frame,pow_two]

theorem mix_semantics (xs : List RawRat) (p q t : Expr) :
    semantics xs (mix p q t)=(1-semantics xs t)*semantics xs p+semantics xs t*semantics xs q := by
  rfl

theorem ordinaryX_semantics (xs : List RawRat) (a mu : Expr) :
    semantics xs (ordinaryX a mu)=(ordinary (semantics xs a) (semantics xs mu)).1 := by
  simp only [ordinaryX,mix_semantics,originalX_semantics,semantics,ordinary,ConvexSeparation.mix,frame]
  ring

theorem ordinaryY_semantics (xs : List RawRat) (a mu : Expr) :
    semantics xs (ordinaryY a mu)=(ordinary (semantics xs a) (semantics xs mu)).2 := by
  simp only [ordinaryY,mix_semantics,semantics,ordinary,ConvexSeparation.mix,original,frame]

theorem chord_semantics (xs : List RawRat) (a b y : Expr) :
    semantics xs (chord a b y)=chordX (semantics xs a) (semantics xs b) (semantics xs y) := by
  simp only [chord,semantics,Op.eval,(constants xs).2.2.2.1,(constants xs).2.2.2.2.1,chordX]
  ring

theorem leftHeight_semantics (xs : List RawRat) (a b mu : Expr) :
    semantics xs (leftHeight a b mu)=RankGap.leftHeight (semantics xs a) (semantics xs b) (semantics xs mu) := rfl
theorem rightHeight_semantics (xs : List RawRat) (a b mu : Expr) :
    semantics xs (rightHeight a b mu)=RankGap.rightHeight (semantics xs a) (semantics xs b) (semantics xs mu) := rfl

theorem leftRankX_semantics (xs : List RawRat) (a b tau w mu s : Expr) :
    semantics xs (leftRankX a b tau w mu s)=
      (leftRank (semantics xs a) (semantics xs b) (semantics xs tau) (semantics xs w)
        (semantics xs mu) (semantics xs s)).1 := by
  simp only [leftRankX,semantics,Op.eval,(constants xs).1,chord_semantics,clone_semantics,
    leftHeight_semantics,leftRank,gapLowerX,gapUpperX]

theorem rightRankX_semantics (xs : List RawRat) (a b tau w mu s : Expr) :
    semantics xs (rightRankX a b tau w mu s)=
      (rightRank (semantics xs a) (semantics xs b) (semantics xs tau) (semantics xs w)
        (semantics xs mu) (semantics xs s)).1 := by
  simp only [rightRankX,semantics,Op.eval,(constants xs).1,chord_semantics,clone_semantics,
    rightHeight_semantics,rightRank]

inductive Formula where
  | macro | dummy | frameParameter | programScale | cloneScale | clone
  | originalX | frameX | ordinaryX | ordinaryY | leftRankX | leftRankY | rightRankX | rightRankY
  deriving DecidableEq, Repr

def code : Formula→Expr
  | .macro => sourceMacro (.input 0) (.input 1) (.input 2)
  | .dummy => dummy (.input 0) (.input 1)
  | .frameParameter => frameParameter (.input 0) (.input 1)
  | .programScale => programScale (.input 0) (.input 1)
  | .cloneScale => cloneScale (.input 0) (.input 1) (.input 2)
  | .clone => clone (.input 0) (.input 1) (.input 2) (.input 3)
  | .originalX => originalX (.input 0)
  | .frameX => frameX (.input 0)
  | .ordinaryX => ordinaryX (.input 0) (.input 1)
  | .ordinaryY => ordinaryY (.input 0) (.input 1)
  | .leftRankX => leftRankX (.input 0) (.input 1) (.input 2) (.input 3) (.input 4) (.input 5)
  | .leftRankY => leftHeight (.input 0) (.input 1) (.input 4)
  | .rightRankX => rightRankX (.input 0) (.input 1) (.input 2) (.input 3) (.input 4) (.input 5)
  | .rightRankY => rightHeight (.input 0) (.input 1) (.input 4)

theorem nodes_bound (f : Formula) : nodes (code f)≤2048 := by
  cases f <;> decide

theorem budget_nodes (L : ℕ) (e : Expr) : budget L e≤nodes e*(L+1) := by
  induction e with
  | input i => simp [budget,nodes]
  | zero => simp [budget,nodes]
  | one => simp [budget,nodes]
  | neg a ih => simp only [budget,nodes]; nlinarith
  | app op a b ha hb =>
    have ho : op.budget (budget L a) (budget L b)≤budget L a+budget L b+1 := by
      cases op <;> simp only [Op.budget] <;> omega
    simp only [budget,nodes]
    nlinarith

/-- Every intermediate word of every coordinate formula has this bound;
the interpreter also counts all input-list reads and all bit operations. -/
theorem formula_resources (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) (f : Formula) :
    (eval xs (code f)).result.Valid ∧
    (eval xs (code f)).result.width≤2048*(L+1) ∧
    (eval xs (code f)).steps≤5000*2048*(xs.length+2048*(L+1)+1)^2 ∧
    ∀r∈trace xs (code f), r.width≤2048*(L+1) := by
  have hb := (budget_nodes L (code f)).trans (Nat.mul_le_mul_right (L+1) (nodes_bound f))
  refine ⟨eval_valid xs hv _,(eval_width xs L hL hv hw _).trans hb,?_,?_⟩
  · exact (eval_steps xs L hL hv hw _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 5000 (nodes_bound f))
        (Nat.pow_le_pow_left (by omega) 2))
  · intro r hr
    exact (trace_width xs L hL hv hw _ r hr).trans hb

#print axioms macro_semantics
#print axioms dummy_semantics
#print axioms programScale_semantics
#print axioms cloneScale_semantics
#print axioms clone_semantics
#print axioms ordinaryX_semantics
#print axioms ordinaryY_semantics
#print axioms leftRankX_semantics
#print axioms rightRankX_semantics
#print axioms formula_resources
end Q4.Candidate.GeometryBitExpressions
