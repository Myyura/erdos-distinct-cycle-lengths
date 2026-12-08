import Q4.Candidate.RawRatExpression
import Q4.Candidate.UniformInsertion

/-! Reification of the actual insertion formula into the closed binary-word
rational interpreter. Natural grid dimensions/ranks are supplied as words. -/
namespace Q4.Candidate.GeometryExpression
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.ConvexSeparation

/-- Package a natural input word as a positive-denominator rational. -/
def naturalRaw (w : Word) : RawRat := ⟨false,w,[true]⟩

theorem naturalRaw_valid (w : Word) : (naturalRaw w).Valid := by
  norm_num [naturalRaw,RawRat.Valid,value,bit]

theorem naturalRaw_decode (w : Word) : (naturalRaw w).decode=(value w:ℚ) := by
  simp [naturalRaw,RawRat.decode,RawRat.num,value,bit]

theorem naturalRaw_width (w : Word) : (naturalRaw w).width=max w.length 1 := rfl

def twoCode : Expr := .app .add .one .one

def insertionCode (coordinate rank : ℕ) : Expr :=
  .app .add (.input coordinate) (.app .mul (.input 2)
    (.app .sub (.app .div (.app .add (.input rank) .one) (.app .add (.input 3) .one))
      (.app .div .one twoCode)))

def insertionEnv (r : RawRat×RawRat) (delta : RawRat) (m i j : Word) : List RawRat :=
  [r.1,r.2,delta,naturalRaw m,naturalRaw i,naturalRaw j]

def rawInsertionPoint (r : RawRat×RawRat) (delta : RawRat) (m i j : Word) : Run (RawRat×RawRat) :=
  let xs := insertionEnv r delta m i j
  let x := eval xs (insertionCode 0 4)
  let y := eval xs (insertionCode 1 5)
  ⟨(x.result,y.result),x.steps+y.steps+10⟩

theorem insertionEnv_valid (r : RawRat×RawRat) (delta : RawRat) (m i j : Word)
    (hr : r.1.Valid∧r.2.Valid) (hd : delta.Valid) : ∀x∈insertionEnv r delta m i j,x.Valid := by
  intro x hx
  simp only [insertionEnv,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hr.1
  · exact hr.2
  · exact hd
  · exact naturalRaw_valid m
  · exact naturalRaw_valid i
  · exact naturalRaw_valid j

theorem insertionEnv_width (r : RawRat×RawRat) (delta : RawRat) (m i j : Word) (L : ℕ)
    (hL : 1≤L) (hr : r.1.width≤L ∧ r.2.width≤L) (hd : delta.width≤L)
    (hm : m.length≤L) (hi : i.length≤L) (hj : j.length≤L) :
    ∀x∈insertionEnv r delta m i j,x.width≤L := by
  intro x hx
  simp only [insertionEnv,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hr.1
  · exact hr.2
  · exact hd
  · exact max_le hm hL
  · exact max_le hi hL
  · exact max_le hj hL

theorem insertionCode_budget (coordinate rank L : ℕ) : budget L (insertionCode coordinate rank)=4*L+10 := by
  simp only [insertionCode,twoCode,budget,Op.budget]
  omega

theorem insertionCode_nodes (coordinate rank : ℕ) : nodes (insertionCode coordinate rank)=17 := rfl

theorem rawInsertionPoint_formula (r : RawRat×RawRat) (delta : RawRat) (m i j : Word)
    (hr : r.1.Valid∧r.2.Valid) (hd : delta.Valid) :
    ((rawInsertionPoint r delta m i j).result.1.decode,(rawInsertionPoint r delta m i j).result.2.decode)=
      (r.1.decode+delta.decode*(((value i:ℚ)+1)/((value m:ℚ)+1)-1/2),
       r.2.decode+delta.decode*(((value j:ℚ)+1)/((value m:ℚ)+1)-1/2)) := by
  have hv := insertionEnv_valid r delta m i j hr hd
  have hx := eval_correct _ hv (insertionCode 0 4)
  have hy := eval_correct _ hv (insertionCode 1 5)
  simp only [rawInsertionPoint]
  rw [hx,hy]
  norm_num [insertionCode,twoCode,semantics,Op.eval,insertionEnv,naturalRaw_decode]

theorem rawInsertionPoint_valid (r : RawRat×RawRat) (delta : RawRat) (m i j : Word)
    (hr : r.1.Valid∧r.2.Valid) (hd : delta.Valid) :
    (rawInsertionPoint r delta m i j).result.1.Valid ∧ (rawInsertionPoint r delta m i j).result.2.Valid := by
  have hv := insertionEnv_valid r delta m i j hr hd
  exact ⟨eval_valid _ hv _,eval_valid _ hv _⟩

/-- Equality to the existing finite grid point, preserving its actual ranks. -/
theorem actual_insertion_eq (r : RawRat×RawRat) (delta : RawRat) (mw iw jw : Word)
    (hr : r.1.Valid∧r.2.Valid) (hd : delta.Valid) {m : ℕ} (ij : Fin m×Fin m)
    (hm : value mw=m) (hi : value iw=ij.1.val) (hj : value jw=ij.2.val) :
    ((rawInsertionPoint r delta mw iw jw).result.1.decode,(rawInsertionPoint r delta mw iw jw).result.2.decode)=
      insertionPoint (r.1.decode,r.2.decode) delta.decode ij := by
  rw [rawInsertionPoint_formula r delta mw iw jw hr hd,insertion_coordinate,hm,hi,hj]

theorem rawInsertionPoint_resources (r : RawRat×RawRat) (delta : RawRat) (m i j : Word) (L : ℕ)
    (hL : 1≤L) (hrv : r.1.Valid∧r.2.Valid) (hdv : delta.Valid)
    (hr : r.1.width≤L ∧ r.2.width≤L) (hd : delta.width≤L)
    (hm : m.length≤L) (hi : i.length≤L) (hj : j.length≤L) :
    (rawInsertionPoint r delta m i j).result.1.width≤4*L+10 ∧
    (rawInsertionPoint r delta m i j).result.2.width≤4*L+10 ∧
    (rawInsertionPoint r delta m i j).steps≤170001*(4*L+17)^2 := by
  have hv := insertionEnv_valid r delta m i j hrv hdv
  have hw := insertionEnv_width r delta m i j L hL hr hd hm hi hj
  have hx := eval_width _ L hL hv hw (insertionCode 0 4)
  have hy := eval_width _ L hL hv hw (insertionCode 1 5)
  have cx := eval_steps _ L hL hv hw (insertionCode 0 4)
  have cy := eval_steps _ L hL hv hw (insertionCode 1 5)
  simp only [insertionCode_budget,insertionCode_nodes,insertionEnv,List.length_cons,List.length_nil] at hx hy cx cy
  simp only [rawInsertionPoint,insertionEnv]
  refine ⟨hx,hy,?_⟩
  nlinarith

#print axioms naturalRaw_valid
#print axioms naturalRaw_decode
#print axioms naturalRaw_width
#print axioms insertionEnv_valid
#print axioms insertionEnv_width
#print axioms insertionCode_budget
#print axioms insertionCode_nodes
#print axioms rawInsertionPoint_formula
#print axioms rawInsertionPoint_valid
#print axioms actual_insertion_eq
#print axioms rawInsertionPoint_resources

end Q4.Candidate.GeometryExpression
