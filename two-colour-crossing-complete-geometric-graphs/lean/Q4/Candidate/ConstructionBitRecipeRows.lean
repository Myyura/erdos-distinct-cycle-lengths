import Q4.Candidate.ConstructionBitRecipeRank
import Q4.Candidate.ConstructionBitRecipeOrdinary

/-! Four-family counts from explicit signed/natural field tables. The only
semantic inputs are the fields; the counts and cumulative corrections are
computed by the proved binary algorithms. -/
namespace Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.ProgramCount

structure FieldRow where
  beta : SignedWord
  alphaLeft : SignedWord
  alphaRight : SignedWord
  slopeLeft : Word
  slopeRight : Word
  weightsLeft : List Word
  weightsRight : List Word
  deriving Repr

structure CountRow where
  ordinaryLeft : Word
  ordinaryRight : Word
  rankLeft : List Word
  rankRight : List Word
  deriving Repr

def CountRow.decode (r : CountRow) : ℕ×ℕ×List ℕ×List ℕ :=
  (value r.ordinaryLeft,value r.ordinaryRight,r.rankLeft.map value,r.rankRight.map value)

def rowRun (A T : SignedWord) (j : Word) (f : FieldRow) (gaps : ℕ) : Run CountRow :=
  let l := scan f.slopeLeft f.weightsLeft gaps
  let r := scan f.slopeRight f.weightsRight gaps
  let a := ordinaryRun true A T f.beta f.alphaLeft j r.result.cumulative
  let b := ordinaryRun false A T f.beta f.alphaRight j r.result.cumulative
  ⟨⟨a.result,b.result,l.result.counts,r.result.counts⟩,l.steps+r.steps+a.steps+b.steps+5⟩

def fieldRecipe {S : ℕ} (A T : SignedWord) (rows : Fin S→FieldRow) (gaps : ℕ) : Recipe S where
  A := A.decode
  T := T.decode
  offset j := (rows j).beta.decode-(ComputedRecipe.rankScan (value (rows j).slopeRight)
    (weightValue (rows j).weightsRight) gaps).1
  ordinaryLeftWeight j := (rows j).alphaLeft.decode
  ordinaryRightWeight j := (rows j).alphaRight.decode
  leftSlope j := value (rows j).slopeLeft
  rightSlope j := value (rows j).slopeRight
  leftWeight j := weightValue (rows j).weightsLeft
  rightWeight j := weightValue (rows j).weightsRight

theorem rowRun_recipe {S : ℕ} (A T : SignedWord) (rows : Fin S→FieldRow) (gaps : ℕ)
    (j : Fin S) (jw : Word) (hj : value jw=j.val) :
    (rowRun A T jw (rows j) gaps).result.decode=
      (ordinaryLeft (fieldRecipe A T rows gaps) j,ordinaryRight (fieldRecipe A T rows gaps) j,
        (List.range gaps).map (rankLeft (fieldRecipe A T rows gaps) j),
        (List.range gaps).map (rankRight (fieldRecipe A T rows gaps) j)) := by
  have hl := (scan_value (rows j).slopeLeft (rows j).weightsLeft gaps).2
  have hr := (scan_value (rows j).slopeRight (rows j).weightsRight gaps).2
  have hc := congrArg Prod.fst hr
  have hls := congrArg Prod.snd hl
  have hrs := congrArg Prod.snd hr
  rw [ComputedRecipe.rankScan_eq] at hls hrs
  dsimp only at hc hls hrs
  simp only [rowRun,CountRow.decode,ordinaryRun_value,Bool.false_eq_true,ite_false,ite_true,sub_zero,hj,hc,hls,hrs,
    ProgramCount.ordinaryLeft,ProgramCount.ordinaryRight,fieldRecipe]
  rfl

def FieldsBound (L : ℕ) (f : FieldRow) : Prop :=
  f.beta.width≤L ∧ f.alphaLeft.width≤L ∧ f.alphaRight.width≤L ∧
  f.slopeLeft.length≤L ∧ f.slopeRight.length≤L ∧
  (∀w∈f.weightsLeft,w.length≤L) ∧ (∀w∈f.weightsRight,w.length≤L)

def CountsBound (L : ℕ) (r : CountRow) : Prop :=
  r.ordinaryLeft.length≤L ∧ r.ordinaryRight.length≤L ∧
  (∀w∈r.rankLeft,w.length≤L) ∧ (∀w∈r.rankRight,w.length≤L)

def rowStepBound (N L tableLength : ℕ) : ℕ :=
  2*N*scanStepBound N L tableLength+200000*(6*((N+1)*(L+5))+12)^2+7

theorem rowRun_resources (A T : SignedWord) (j : Word) (f : FieldRow) (gaps N L tableLength : ℕ)
    (hn : gaps≤N) (hL : 1≤L) (hA : A.width≤L) (hT : T.width≤L) (hj : j.length≤L)
    (hf : FieldsBound L f) (hl : f.weightsLeft.length≤tableLength) (hr : f.weightsRight.length≤tableLength) :
    CountsBound (6*((N+1)*(L+5))+5) (rowRun A T j f gaps).result ∧
    (rowRun A T j f gaps).steps≤rowStepBound N L tableLength := by
  rcases hf with ⟨hb,ha,hb',hs,ht,hw,hw'⟩
  let W := (N+1)*(L+5)
  have hW : 1≤W := by dsimp [W]; nlinarith
  have hLW : L≤W := by dsimp [W]; nlinarith
  have hlim : (gaps+1)*(L+5)≤W := Nat.mul_le_mul_right _ (by omega)
  have lw := scan_width f.slopeLeft f.weightsLeft gaps L hs hw
  have rw := scan_width f.slopeRight f.weightsRight gaps L ht hw'
  have cw := rw.2.1.trans hlim
  have aw := ordinaryRun_resources true A T f.beta f.alphaLeft j
    (scan f.slopeRight f.weightsRight gaps).result.cumulative W hW
    (hA.trans hLW) (hT.trans hLW) (hb.trans hLW) (ha.trans hLW) (hj.trans hLW) cw
  have bw := ordinaryRun_resources false A T f.beta f.alphaRight j
    (scan f.slopeRight f.weightsRight gaps).result.cumulative W hW
    (hA.trans hLW) (hT.trans hLW) (hb.trans hLW) (hb'.trans hLW) (hj.trans hLW) cw
  have ls := scan_steps f.slopeLeft f.weightsLeft gaps N L hn hs hw
  have rs := scan_steps f.slopeRight f.weightsRight gaps N L hn ht hw'
  constructor
  · refine ⟨aw.1,bw.1,?_,?_⟩
    · intro w hw; exact (lw.2.2 w hw).trans (hlim.trans (by omega))
    · intro w hw; exact (rw.2.2 w hw).trans (hlim.trans (by omega))
  · change _+_+_+_+5≤_
    have hls : (scan f.slopeLeft f.weightsLeft gaps).steps≤N*scanStepBound N L tableLength+1 :=
      ls.trans (Nat.add_le_add_right (Nat.mul_le_mul hn (by unfold scanStepBound; omega)) _)
    have hrs : (scan f.slopeRight f.weightsRight gaps).steps≤N*scanStepBound N L tableLength+1 :=
      rs.trans (Nat.add_le_add_right (Nat.mul_le_mul hn (by unfold scanStepBound; omega)) _)
    change _≤2*N*scanStepBound N L tableLength+200000*(6*W+12)^2+7
    nlinarith [aw.2,bw.2]

/-- This table evaluator increments the site index by the binary adder and
retains each completed row. It does not re-evaluate rank prefixes. -/
def rowsRun (A T : SignedWord) (gaps : ℕ) (j : Word) : List FieldRow → Run (List CountRow)
  | [] => ⟨[],1⟩
  | f::fs =>
    let row := rowRun A T j f gaps
    let next := add j [true]
    let rest := rowsRun A T gaps next.result fs
    ⟨row.result::rest.result,row.steps+next.steps+rest.steps+3⟩

theorem rowsRun_length (A T : SignedWord) (gaps : ℕ) (j : Word) (fs : List FieldRow) :
    (rowsRun A T gaps j fs).result.length=fs.length := by
  induction fs generalizing j with
  | nil => rfl
  | cons f fs ih => simp [rowsRun,ih]

/-- Every returned row has its exact recipe count interpretation; the
index relation is maintained by actual binary increments. -/
theorem rowsRun_values (A T : SignedWord) (gaps : ℕ) (j : Word) (fs : List FieldRow) :
    ((rowsRun A T gaps j fs).result.map CountRow.decode)=
      fs.mapIdx (fun i f => (rowRun A T ((value j+i).bits) f gaps).result.decode) := by
  induction fs generalizing j with
  | nil => rfl
  | cons f fs ih =>
    simp only [rowsRun,List.map_cons,ih,List.mapIdx_cons]
    congr 1
    · simp only [rowRun,CountRow.decode,ordinaryRun_value,value_bits,Nat.add_zero]
    · congr 1
      funext i f
      simp only [rowRun,CountRow.decode,ordinaryRun_value,value_bits,add_value,value,bit,ite_true]
      congr 2 <;> congr 2 <;> push_cast <;> ring

theorem rowsRun_resources (A T : SignedWord) (gaps N L D : ℕ) (j : Word) (fs : List FieldRow)
    (hn : gaps≤N) (hL : 1≤L) (hA : A.width≤L) (hT : T.width≤L)
    (hj : j.length+2*fs.length≤L)
    (hf : ∀f∈fs,FieldsBound L f ∧ f.weightsLeft.length≤D ∧ f.weightsRight.length≤D) :
    (∀r∈(rowsRun A T gaps j fs).result,CountsBound (6*((N+1)*(L+5))+5) r) ∧
    (rowsRun A T gaps j fs).steps≤fs.length*(rowStepBound N L D+10*L+16)+1 := by
  induction fs generalizing j with
  | nil => simp [rowsRun]
  | cons f fs ih =>
    have hh := hf f (by simp)
    have hrow := rowRun_resources A T j f gaps N L D hn hL hA hT (by simp at hj; omega) hh.1 hh.2.1 hh.2.2
    have hnxt := add_length j [true]
    have snxt := add_steps j [true]
    simp only [List.length_cons,List.length_nil] at hnxt snxt
    have hidx : (add j [true]).result.length+2*fs.length≤L := by
      simp only [List.length_cons] at hj
      omega
    have ht := ih (add j [true]).result hidx (fun f hf' => hf f (by simp [hf']))
    constructor
    · intro r hr
      simp only [rowsRun,List.mem_cons] at hr
      rcases hr with rfl|hr
      · exact hrow.1
      · exact ht.1 r hr
    · simp only [rowsRun,List.length_cons]
      nlinarith [hrow.2,ht.2]

#print axioms rowRun_recipe
#print axioms rowRun_resources
#print axioms rowsRun_length
#print axioms rowsRun_values
#print axioms rowsRun_resources
end Q4.Candidate.ConstructionBitRecipe
