import Q4.Candidate.RawRatExpression
import Q4.Candidate.ComputedGeometry

/-! The macro separation is computed by a closed expression over an explicit
word table. Zero gaps are replaced by the sentinel one by a word-level test;
no rational filtering, sorting, or reduced-form oracle is used. -/
namespace Q4.Candidate.MacroSpacingBits
open Q4.Candidate.RawRatExpression Q4.Candidate.BinaryWordArithmetic
open Q4.Candidate.OrdinaryNonincident

def absCode (a : Expr) : Expr := .neg (.app .min a (.neg a))

theorem absCode_semantics (xs : List RawRat) (a : Expr) :
    semantics xs (absCode a)=|semantics xs a| := by
  simp only [absCode,semantics,Op.eval]
  by_cases h : 0≤semantics xs a
  · rw [min_eq_right (by linarith),neg_neg,abs_of_nonneg h]
  · rw [min_eq_left (by linarith),abs_of_neg (by linarith)]

def gapCode (i j : ℕ) : Expr := .app .nz (absCode (.app .sub (.input i) (.input j))) .one

theorem gapCode_semantics (xs : List RawRat) (i j : ℕ) :
    semantics xs (gapCode i j)=
      if ((xs[i]?).getD rawZero).decode=((xs[j]?).getD rawZero).decode then 1
      else |((xs[i]?).getD rawZero).decode-((xs[j]?).getD rawZero).decode| := by
  simp only [gapCode,semantics,Op.eval,absCode_semantics,abs_eq_zero,sub_eq_zero]

def gapCodes (m : ℕ) : List Expr :=
  (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => gapCode i.val j.val))

def spacingCode (m : ℕ) : Expr := minExpr .one (gapCodes m)

private theorem min_le_seed (xs : List RawRat) (seed : Expr) (es : List Expr) :
    semantics xs (minExpr seed es)≤semantics xs seed := by
  induction es with
  | nil => rfl
  | cons e es ih => exact (min_le_right _ _).trans ih

private theorem min_le_mem (xs : List RawRat) (seed : Expr) (es : List Expr) (e : Expr) (he : e∈es) :
    semantics xs (minExpr seed es)≤semantics xs e := by
  induction es with
  | nil => simp at he
  | cons a as ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl|he
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih he)

private theorem le_min (xs : List RawRat) (seed : Expr) (es : List Expr) (r : ℚ)
    (hs : r≤semantics xs seed) (he : ∀e∈es,r≤semantics xs e) :
    r≤semantics xs (minExpr seed es) := by
  induction es with
  | nil => exact hs
  | cons a as ih =>
    exact _root_.le_min (he a (by simp)) (ih (fun e h => he e (by simp [h])))

private theorem input_get (xs : List RawRat) (i : Fin xs.length) :
    ((xs[i.val]?).getD rawZero).decode=(xs.get i).decode := by
  simp [i.isLt]

private theorem get_mem_table (xs : List RawRat) (i : Fin xs.length) :
    (xs.get i).decode∈(xs.map RawRat.decode).toFinset := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩)

private theorem mem_table_get (xs : List RawRat) (r : ℚ)
    (hr : r∈(xs.map RawRat.decode).toFinset) : ∃i : Fin xs.length,(xs.get i).decode=r := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  exact ⟨i,congrArg RawRat.decode hi⟩

private theorem gap_mem (m : ℕ) (i j : Fin m) : gapCode i.val j.val∈gapCodes m := by
  simp only [gapCodes,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  exact ⟨i,j,rfl⟩

/-- Exact agreement with the same finite macro margin used by the geometry
proof, including empty tables and repeated rational coordinates. -/
theorem spacing_semantics (xs : List RawRat) :
    semantics xs (spacingCode xs.length)=macroSpacing (xs.map RawRat.decode).toFinset := by
  let A := (xs.map RawRat.decode).toFinset
  apply le_antisymm
  · apply Finset.le_min'
    intro r hr
    rcases Finset.mem_insert.mp hr with hr|hr
    · rw [hr]
      exact min_le_seed xs .one (gapCodes xs.length)
    · obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hab,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨i,hi⟩ := mem_table_get xs a (Finset.mem_product.mp hab).1
      obtain ⟨j,hj⟩ := mem_table_get xs b (Finset.mem_product.mp hab).2
      have hh := min_le_mem xs .one (gapCodes xs.length) (gapCode i.val j.val) (gap_mem _ i j)
      rw [gapCode_semantics,input_get,input_get,hi,hj,ite_eq_right_iff.mpr (fun h => False.elim (hne h))] at hh
      exact hh
  · apply le_min
    · exact macroSpacing_le_one A
    · intro e he
      obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      rw [gapCode_semantics,input_get,input_get]
      split_ifs with h
      · exact macroSpacing_le_one A
      · exact macroSpacing_le A _ _ (get_mem_table xs j) (get_mem_table xs i) h

theorem gap_budget (L i j : ℕ) : budget L (gapCode i j)=2*L+1 := by
  simp [gapCode,absCode,budget,Op.budget]
  omega

theorem gap_nodes (i j : ℕ) : nodes (gapCode i j)=11 := rfl

theorem gapCodes_length (m : ℕ) : (gapCodes m).length=m*m := by
  simp [gapCodes,List.length_flatMap]

theorem spacing_budget (L m : ℕ) : budget L (spacingCode m)≤2*L+1 := by
  apply minExpr_budget
  · simp [budget]
  · intro e he
    obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact (gap_budget L i.val j.val).le

theorem spacing_nodes (m : ℕ) : nodes (spacingCode m)≤12*m*m+1 := by
  have h := minExpr_nodes 11 (.one) (gapCodes m) (by
    intro e he
    obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact (gap_nodes i.val j.val).le)
  simpa [spacingCode,gapCodes_length,nodes,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

theorem spacing_run (xs : List RawRat) (L : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) :
    (eval xs (spacingCode xs.length)).result.decode=macroSpacing (xs.map RawRat.decode).toFinset ∧
    (eval xs (spacingCode xs.length)).result.Valid ∧
    (eval xs (spacingCode xs.length)).result.width≤2*L+1 ∧
    (eval xs (spacingCode xs.length)).steps≤
      5000*(12*xs.length*xs.length+1)*(xs.length+2*L+2)^2 ∧
    ∀r∈trace xs (spacingCode xs.length),r.width≤2*L+1 := by
  have hb := spacing_budget L xs.length
  refine ⟨(eval_correct xs hv _).trans (spacing_semantics xs),eval_valid xs hv _,
    (eval_width xs L hL hv hw _).trans hb,?_,?_⟩
  · exact (eval_steps xs L hL hv hw _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 5000 (spacing_nodes xs.length))
        (Nat.pow_le_pow_left (by omega) 2))
  · intro r hr
    exact (trace_width xs L hL hv hw _ r hr).trans hb

#print axioms spacing_semantics
#print axioms spacing_budget
#print axioms spacing_nodes
#print axioms spacing_run
end Q4.Candidate.MacroSpacingBits
