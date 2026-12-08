import Q4.Candidate.ConstructionBitGeometryBase

/-! Word widths and execution bounds for the indexed base-table evaluator.
The bounds apply to the actual unreduced representations used by the scan. -/
set_option maxRecDepth 4096

namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.InsertionBit Q4.Candidate.GeometryExpression
open Q4.Candidate.GeometryBitExpressions

private theorem add_offset (a b c d : ℕ) (h : a≤b) (hk : c+1≤d) : c+a+1≤b+d := by omega

def flatWidth (L : ℕ) : ℕ := 2048*(2048*(2*L+1)+1)
def flatCost (L : ℕ) : ℕ := 30000000*(flatWidth L+5)^2

theorem flatCloneWord_resources (late : Bool) (s w ix : Word) (tau : RawRat) (L : ℕ)
    (hL : 4≤L) (hs : s.length≤L) (hw : w.length≤L) (hi : ix.length≤L)
    (ht : tau.Valid) (hwt : tau.width≤L) :
    (flatCloneWord late s w ix tau).result.width≤flatWidth L ∧
    (flatCloneWord late s w ix tau).steps≤flatCost L := by
  let qr := divide ix w
  let a := macroWord late (naturalRaw s) (naturalRaw qr.result.quotient)
  let r := formula .clone [a.result,tau,naturalRaw w,naturalRaw qr.result.remainder]
  have hqr := divide_lengths ix w
  change qr.result.quotient.length=ix.length ∧ qr.result.remainder.length≤ ix.length+w.length at hqr
  have hqrv := divide_steps ix w
  change qr.steps≤100*(ix.length+1)*(ix.length+w.length+1) at hqrv
  have hva : ∀x∈[start late,naturalRaw qr.result.quotient,naturalRaw s],x.Valid := by
    simp [start_valid,naturalRaw_valid]
  have hwa : ∀x∈[start late,naturalRaw qr.result.quotient,naturalRaw s],x.width≤2*L := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq,naturalRaw_width]
    have hst := start_width late
    omega
  have ha := formula_resources .macro _ (2*L) (by omega) hva hwa
  change a.result.Valid ∧ a.result.width≤2048*(2*L+1) ∧
    a.steps≤11000000*([start late,naturalRaw qr.result.quotient,naturalRaw s].length+2048*(2*L+1)+1)^2 at ha
  have hvr : ∀x∈[a.result,tau,naturalRaw w,naturalRaw qr.result.remainder],x.Valid := by
    simp [ha.1,ht,naturalRaw_valid]
  have hwr : ∀x∈[a.result,tau,naturalRaw w,naturalRaw qr.result.remainder],x.width≤2048*(2*L+1) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq,naturalRaw_width]
    omega
  have hr := formula_resources .clone _ (2048*(2*L+1)) (by omega) hvr hwr
  change r.result.Valid ∧ r.result.width≤flatWidth L ∧
    r.steps≤11000000*([a.result,tau,naturalRaw w,naturalRaw qr.result.remainder].length+flatWidth L+1)^2 at hr
  refine ⟨hr.2.1,?_⟩
  have hfw : 2048*(2*L+1)≤flatWidth L := by dsimp [flatWidth]; omega
  have hlw : L+1≤flatWidth L := by dsimp [flatWidth]; omega
  have hac : a.steps≤11000000*(flatWidth L+5)^2 := ha.2.2.trans (by
    simp only [List.length_cons,List.length_nil]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact add_offset _ _ 3 5 hfw (by omega))
  have hrc : r.steps≤11000000*(flatWidth L+5)^2 := by
    convert hr.2.2 using 1
    simp only [List.length_cons,List.length_nil]
    ring
  have hqc : qr.steps≤200*(flatWidth L+5)^2 := hqrv.trans (by
    calc
      100*(ix.length+1)*(ix.length+w.length+1)≤100*(flatWidth L+5)*(2*(flatWidth L+5)) := by
        gcongr <;> omega
      _ = 200*(flatWidth L+5)^2 := by ring)
  change qr.steps+a.steps+r.steps+12≤flatCost L
  dsimp only [flatCost]
  nlinarith

def parameterWidth (L : ℕ) : ℕ := flatWidth L
def selectionCost (L : ℕ) : ℕ := flatCost L+100*L+20

theorem selectParameter_resources (s d w ix early middle : Word) (tau : RawRat) (L : ℕ)
    (hL : 4≤L) (hs : s.length≤L) (hd : d.length≤L) (hw : w.length≤L)
    (hi : ix.length≤L) (he : early.length≤L) (hm : middle.length≤L)
    (ht : tau.Valid) (hwt : tau.width≤L) :
    (selectParameter s d w ix early middle tau).result.width≤parameterWidth L ∧
    (selectParameter s d w ix early middle tau).steps≤selectionCost L := by
  have hc := compare_steps ix early
  have hcc := compare_steps ix middle
  have hse := subtract_steps ix early
  have hsm := subtract_steps ix middle
  have hsew : (subtract ix early).result.length≤L := by rw [subtract_length]; omega
  have hsmw : (subtract ix middle).result.length≤L := by rw [subtract_length]; omega
  have hf := flatCloneWord_resources false s w ix tau L hL hs hw hi ht hwt
  have hl := flatCloneWord_resources true s w (subtract ix middle).result tau L hL hs hw hsmw ht hwt
  have hvd : ∀x∈[naturalRaw (subtract ix early).result,naturalRaw d],x.Valid := by simp [naturalRaw_valid]
  have hwd : ∀x∈[naturalRaw (subtract ix early).result,naturalRaw d],x.width≤L := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq,naturalRaw_width]
    omega
  have hdd := formula_resources .dummy _ L (by omega) hvd hwd
  have hdw : (dummyWord (naturalRaw d) (naturalRaw (subtract ix early).result)).result.width≤flatWidth L := by
    apply hdd.2.1.trans
    dsimp [flatWidth]
    omega
  have hdc : (dummyWord (naturalRaw d) (naturalRaw (subtract ix early).result)).steps≤flatCost L := by
    apply hdd.2.2.trans
    unfold flatCost
    apply Nat.mul_le_mul (by omega)
    apply Nat.pow_le_pow_left
    simp only [List.length_cons,List.length_nil]
    dsimp [flatWidth]
    omega
  simp only [selectParameter]
  split_ifs <;> simp only [parameterWidth,selectionCost] <;> constructor <;> omega

def pointWidth (L : ℕ) : ℕ := 2048*(parameterWidth L+1)
def parameterCost (S D W _i L : ℕ) : ℕ :=
  W*(S+3)+D+22+180*(L+1)^2+selectionCost L

theorem parameter_resources (S D W : ℕ) (tau : RawRat) (i L : ℕ)
    (hL : 4≤L) (hS : S+1≤L) (hD : D+1≤L) (hW : W+1≤L)
    (hi : i+1≤L) (hC : S*W+D+1≤L) (ht : tau.Valid) (hwt : tau.width≤L) :
    (parameter S D W tau i).result.width≤parameterWidth L ∧
    (parameter S D W tau i).steps≤parameterCost S D W i L := by
  have hl (k : ℕ) (hk : k+1≤L) : (unaryWord k).result.length≤L := (unaryWord_length k).trans hk
  have hc := selectParameter_resources (unaryWord S).result (unaryWord D).result (unaryWord W).result
    (unaryWord i).result (unaryWord (S*W)).result (unaryWord (S*W+D)).result tau L hL
    (hl S hS) (hl D hD) (hl W hW) (hl i hi) (hl _ (by omega)) (hl _ hC) ht hwt
  have hsteps (k : ℕ) (hk : k+1≤L) : (unaryWord k).steps≤30*(L+1)^2 :=
    (unaryWord_steps k).trans (by gcongr; omega)
  have cs := hsteps S hS
  have cd := hsteps D hD
  have cw := hsteps W hW
  have ci := hsteps i hi
  have ce := hsteps (S*W) (by omega)
  have cm := hsteps (S*W+D) hC
  simp only [parameter,unaryMul_result,unaryAdd_result]
  refine ⟨hc.1,?_⟩
  simp only [unaryMul_steps,unaryAdd_steps,parameterCost]
  omega

theorem originalPoint_resources (S D W : ℕ) (tau : RawRat) (i L : ℕ)
    (hL : 4≤L) (hS : S+1≤L) (hD : D+1≤L) (hW : W+1≤L)
    (hi : i+1≤L) (hC : S*W+D+1≤L) (ht : tau.Valid) (hwt : tau.width≤L) :
    (originalPoint S D W tau i).result.width≤pointWidth L ∧
    (originalPoint S D W tau i).steps≤parameterCost S D W i L+11000000*(pointWidth L+2)^2+4 := by
  have hy := parameter_resources S D W tau i L hL hS hD hW hi hC ht hwt
  have hyv := parameter_valid S D W tau i ht
  have hx := formula_resources .originalX [(parameter S D W tau i).result] (parameterWidth L)
    (by dsimp [parameterWidth,flatWidth]; omega) (by simp [hyv]) (by simpa using hy.1)
  constructor
  · change max _ _≤pointWidth L
    apply max_le hx.2.1
    exact hy.1.trans (by omega)
  · have hxc := hx.2.2
    simp only [List.length_cons,List.length_nil] at hxc
    change (parameter S D W tau i).steps+(formula .originalX [(parameter S D W tau i).result]).steps+4≤_
    have hxc' : (formula .originalX [(parameter S D W tau i).result]).steps≤11000000*(pointWidth L+2)^2 := by
      convert hxc using 1; unfold pointWidth; ring
    omega

def pointCost (S D W L : ℕ) : ℕ := parameterCost S D W 0 L+
  33000000*(pointWidth L+3)^2+66*(L+1)^2+10

theorem framePoint_resources (B i L : ℕ) (hL : 4≤L) (hB : B+1≤L) (hi : i+1≤L) :
    (framePoint B i).result.width≤pointWidth L ∧
    (framePoint B i).steps≤33000000*(pointWidth L+3)^2+66*(L+1)^2+10 := by
  let y := formula .frameParameter [(natural i).result,(natural B).result]
  let x := formula .frameX [y.result]
  have hbw : (natural B).result.width≤L := (natural_width B).trans hB
  have hiw : (natural i).result.width≤L := (natural_width i).trans hi
  have hy := formula_resources .frameParameter [(natural i).result,(natural B).result] L (by omega)
    (by simp [natural_valid]) (by simp [hbw,hiw])
  change y.result.Valid ∧ y.result.width≤2048*(L+1) ∧
    y.steps≤11000000*([(natural i).result,(natural B).result].length+2048*(L+1)+1)^2 at hy
  have hyp : y.result.width≤parameterWidth L := hy.2.1.trans (by dsimp [parameterWidth,flatWidth]; omega)
  have hx := formula_resources .frameX [y.result] (parameterWidth L)
    (by dsimp [parameterWidth,flatWidth]; omega) (by simp [hy.1]) (by simpa using hyp)
  change x.result.Valid ∧ x.result.width≤pointWidth L ∧
    x.steps≤11000000*([y.result].length+pointWidth L+1)^2 at hx
  constructor
  · change max x.result.width y.result.width≤pointWidth L
    exact max_le hx.2.1 (hyp.trans (by dsimp [pointWidth]; omega))
  · have hbig : 2048*(L+1)≤pointWidth L := by dsimp [pointWidth,parameterWidth,flatWidth]; omega
    have cy : y.steps≤11000000*(pointWidth L+3)^2 := hy.2.2.trans (by
      simp only [List.length_cons,List.length_nil]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact add_offset _ _ 2 3 hbig (by omega))
    have cx : x.steps≤11000000*(pointWidth L+3)^2 := hx.2.2.trans (by
      simp only [List.length_cons,List.length_nil]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact add_offset _ _ 1 3 (le_refl _) (by omega))
    have cb : (natural B).steps≤33*(L+1)^2 := (natural_steps B).trans (by gcongr; omega)
    have ci : (natural i).steps≤33*(L+1)^2 := (natural_steps i).trans (by gcongr; omega)
    change (natural B).steps+(natural i).steps+y.steps+x.steps+6≤_
    omega

theorem originalPoint_cost (S D W : ℕ) (tau : RawRat) (i L : ℕ)
    (hL : 4≤L) (hS : S+1≤L) (hD : D+1≤L) (hW : W+1≤L)
    (hi : i+1≤L) (hC : S*W+D+1≤L) (ht : tau.Valid) (hwt : tau.width≤L) :
    (originalPoint S D W tau i).steps≤pointCost S D W L := by
  apply (originalPoint_resources S D W tau i L hL hS hD hW hi hC ht hwt).2.trans
  unfold pointCost parameterCost
  have hh : 11000000*(pointWidth L+2)^2≤33000000*(pointWidth L+3)^2 := by gcongr <;> omega
  omega

def baseInputWidth (S D W B : ℕ) (tau : RawRat) : ℕ := S*W+D+S*W+B+S+D+W+tau.width+10
def baseBudget (S D W B L : ℕ) : ℕ :=
  W*(S+3)+D+S*W+20+3*(S*W+D+S*W+1)^2+3*(B+1)^2+
  (S*W+D+S*W+B)*(pointCost S D W L+3)

theorem originalCount_steps (S D W : ℕ) : (originalCount S D W).steps=W*(S+3)+D+S*W+6 := by
  simp [originalCount,unaryMul_steps,unaryAdd_steps,unaryMul_result]
  omega

theorem base_width (S D W B : ℕ) (tau : RawRat) (ht : tau.Valid) :
    ∀p∈(base S D W B tau).result,p.width≤pointWidth (baseInputWidth S D W B tau) := by
  intro p hp
  simp only [base_result,List.mem_append,List.mem_map] at hp
  rcases hp with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · apply (originalPoint_resources S D W tau i.val (baseInputWidth S D W B tau)
      (by dsimp [baseInputWidth]; omega) (by dsimp [baseInputWidth]; omega)
      (by dsimp [baseInputWidth]; omega) (by dsimp [baseInputWidth]; omega)
      (by dsimp [baseInputWidth]; omega) (by dsimp [baseInputWidth]; omega) ht
      (by dsimp [baseInputWidth]; omega)).1
  · exact (framePoint_resources B i.val (baseInputWidth S D W B tau)
      (by dsimp [baseInputWidth]; omega) (by dsimp [baseInputWidth]; omega)
      (by dsimp [baseInputWidth]; omega)).1

theorem base_steps (S D W B : ℕ) (tau : RawRat) (ht : tau.Valid) :
    (base S D W B tau).steps≤baseBudget S D W B (baseInputWidth S D W B tau) := by
  let L := baseInputWidth S D W B tau
  let C := (originalCount S D W).result
  have hC : C=S*W+D+S*W := originalCount_result S D W
  have ho (i : Fin C) : (originalPoint S D W tau i.val).steps≤pointCost S D W L := by
    apply originalPoint_cost S D W tau i.val L
    · dsimp [L,baseInputWidth]; omega
    · dsimp [L,baseInputWidth]; omega
    · dsimp [L,baseInputWidth]; omega
    · dsimp [L,baseInputWidth]; omega
    · have hi := i.isLt; dsimp [L,baseInputWidth]; omega
    · dsimp [L,baseInputWidth]; omega
    · exact ht
    · dsimp [L,baseInputWidth]; omega
  have hb (i : Fin B) : (framePoint B i.val).steps≤pointCost S D W L := by
    have hh := (framePoint_resources B i.val L (by dsimp [L,baseInputWidth]; omega)
      (by dsimp [L,baseInputWidth]; omega) (by dsimp [L,baseInputWidth]; omega)).2
    exact hh.trans (by dsimp [pointCost]; omega)
  have hos := mapRun_steps (fun i : Fin C => originalPoint S D W tau i.val) (finRangeRun C).result
    (pointCost S D W L) (fun i _ => ho i)
  have hbs := mapRun_steps (fun i : Fin B => framePoint B i.val) (finRangeRun B).result
    (pointCost S D W L) (fun i _ => hb i)
  rw [show (finRangeRun C).result.length=C by simp [finRangeRun_result]] at hos
  rw [show (finRangeRun B).result.length=B by simp [finRangeRun_result]] at hbs
  have hc := originalCount_steps S D W
  have hci := finRangeRun_steps C
  have hbi := finRangeRun_steps B
  have happ : (appendRun (mapRun (fun i : Fin C => originalPoint S D W tau i.val) (finRangeRun C).result).result
      (mapRun (fun i : Fin B => framePoint B i.val) (finRangeRun B).result).result).steps=C+1 := by
    simp [appendRun_steps,mapRun_result,finRangeRun_result]
  change (originalCount S D W).steps+(finRangeRun C).steps+(finRangeRun B).steps+
    (mapRun (fun i : Fin C => originalPoint S D W tau i.val) (finRangeRun C).result).steps+
    (mapRun (fun i : Fin B => framePoint B i.val) (finRangeRun B).result).steps+
    (appendRun (mapRun (fun i : Fin C => originalPoint S D W tau i.val) (finRangeRun C).result).result
      (mapRun (fun i : Fin B => framePoint B i.val) (finRangeRun B).result).result).steps+6≤_
  rw [happ,hc]
  change _≤baseBudget S D W B L
  dsimp only [baseBudget]
  have hci' : (finRangeRun C).steps≤3*(S*W+D+S*W+1)^2 := by simpa only [hC] using hci
  nlinarith

#print axioms flatCloneWord_resources
#print axioms selectParameter_resources
#print axioms parameter_resources
#print axioms originalPoint_resources
#print axioms framePoint_resources
#print axioms originalPoint_cost
#print axioms originalCount_steps
#print axioms base_width
#print axioms base_steps
end Q4.Candidate.ConstructionBitGeometry
