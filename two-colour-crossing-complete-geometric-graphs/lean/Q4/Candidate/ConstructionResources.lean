import Q4.Candidate.ComputedGeometry
import Q4.Candidate.ComputedRecipe
import Q4.Candidate.ThresholdEncoding

/-! Counted scans used by the construction. Counters are produced by the
recursion, not assigned to a completed computation. A leaf event denotes a
fixed-size exact arithmetic/geometric expression, not one bit operation.
These theorems expose the number of such expressions and list traversals;
binary arithmetic and the representation of stored tables are separate. -/
namespace Q4.Candidate.ConstructionResources
open Q4.Candidate.ConvexSeparation Q4.Candidate.DoubleCapGrid
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramCatalog
open scoped BigOperators

structure Run (α : Type*) where
  value : α
  steps : ℕ
  deriving Repr

/-- One addition and one loop-node event per visited index. -/
def sumRun {α : Type*} [AddCommMonoid α] : (n : ℕ) → (Fin n→Run α) → Run α
  | 0, _ => ⟨0,1⟩
  | n+1, f =>
    let tail := sumRun n (fun i => f i.castSucc)
    let head := f (Fin.last n)
    ⟨tail.value+head.value,tail.steps+head.steps+2⟩

theorem sumRun_value {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n→Run α) :
    (sumRun n f).value=∑i,(f i).value := by
  induction n with
  | zero => simp [sumRun]
  | succ n ih => simp [sumRun,ih,Fin.sum_univ_castSucc]

theorem sumRun_steps {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n→Run α) :
    (sumRun n f).steps=(∑i,(f i).steps)+2*n+1 := by
  induction n with
  | zero => simp [sumRun]
  | succ n ih => simp [sumRun,ih,Fin.sum_univ_castSucc]; omega

theorem sumRun_steps_le {α : Type*} [AddCommMonoid α] (n c : ℕ) (f : Fin n→Run α)
    (h : ∀i,(f i).steps≤c) : (sumRun n f).steps≤n*(c+2)+1 := by
  rw [sumRun_steps]
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => h i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  nlinarith

def mapRun {α β : Type*} (f : α→Run β) : List α→Run (List β)
  | [] => ⟨[],1⟩
  | x::xs =>
    let y := f x
    let ys := mapRun f xs
    ⟨y.value::ys.value,y.steps+ys.steps+1⟩

theorem mapRun_value {α β : Type*} (f : α→Run β) (xs : List α) :
    (mapRun f xs).value=xs.map (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapRun,ih]

theorem mapRun_steps {α β : Type*} (f : α→Run β) (xs : List α) :
    (mapRun f xs).steps=(xs.map (fun x => (f x).steps)).sum+xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapRun,ih]; omega

def filterRun {α : Type*} (f : α→Run Bool) : List α→Run (List α)
  | [] => ⟨[],1⟩
  | x::xs =>
    let test := f x
    let tail := filterRun f xs
    ⟨if test.value then x::tail.value else tail.value,test.steps+tail.steps+1⟩

theorem filterRun_value {α : Type*} (f : α→Run Bool) (xs : List α) :
    (filterRun f xs).value=xs.filter (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [filterRun,ih,List.filter_cons]

theorem filterRun_steps {α : Type*} (f : α→Run Bool) (xs : List α) :
    (filterRun f xs).steps=(xs.map (fun x => (f x).steps)).sum+xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [filterRun,ih]; omega

/-- The inserted sentinel one makes empty minimum tables total. -/
def minRun : List ℚ→Run ℚ
  | [] => ⟨1,1⟩
  | x::xs => let tail := minRun xs; ⟨min x tail.value,tail.steps+2⟩

theorem minRun_steps (xs : List ℚ) : (minRun xs).steps=2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [minRun,ih]; omega

theorem minRun_le_one (xs : List ℚ) : (minRun xs).value≤1 := by
  induction xs with
  | nil => simp [minRun]
  | cons x xs ih => exact (min_le_right _ _).trans ih

theorem minRun_le_mem (xs : List ℚ) (x : ℚ) (hx : x∈xs) : (minRun xs).value≤x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

theorem le_minRun (xs : List ℚ) (a : ℚ) (h1 : a≤1) (hx : ∀x∈xs,a≤x) :
    a≤(minRun xs).value := by
  induction xs with
  | nil => exact h1
  | cons x xs ih =>
    exact le_min (hx x (by simp)) (ih (fun y hy => hx y (by simp [hy])))

/-- No sorting, deduplication, or hidden search is required for the minimum. -/
theorem minRun_value (xs : List ℚ) :
    (minRun xs).value=(insert 1 xs.toFinset).min' (Finset.insert_nonempty _ _) := by
  apply le_antisymm
  · have hm := Finset.min'_mem (insert 1 xs.toFinset) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hm with h|h
    · rw [h]; exact minRun_le_one xs
    · exact minRun_le_mem xs _ (List.mem_toFinset.mp h)
  · apply le_minRun
    · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    · intro x hx
      exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))

/-- A row evaluates each original--frame pair once. The leaf is the closed
proper-crossing predicate plus the explicit canonical spin expression. -/
def pointFieldRun {B O : ℕ} (ys : Fin O→ℚ) (p : Point) (k : Fin B) : Run ℤ :=
  sumRun O (fun j => sumRun B (fun i =>
    ⟨if ProperCross p (frame (frameParameter B k)) (original (ys j)) (frame (frameParameter B i))
      then ComputedRecipe.spin (i,j) else 0,1⟩))

theorem pointFieldRun_value {B O : ℕ} (ys : Fin O→ℚ) (p : Point) (k : Fin B) :
    (pointFieldRun ys p k).value=ComputedRecipe.pointField ys p k := by
  simp only [pointFieldRun,sumRun_value,ComputedRecipe.pointField]

theorem pointFieldRun_steps {B O : ℕ} (ys : Fin O→ℚ) (p : Point) (k : Fin B) :
    (pointFieldRun ys p k).steps=O*(3*B+3)+1 := by
  simp [pointFieldRun,sumRun_steps]
  ring

def totalWeightRun {B O : ℕ} (ys : Fin O→ℚ) (p : Point) : Run ℤ :=
  sumRun B (fun k =>
    let field := pointFieldRun ys p k
    ⟨if field.value<0 then 1 else -1,field.steps+1⟩)

theorem totalWeightRun_value {B O : ℕ} (ys : Fin O→ℚ) (p : Point) :
    (totalWeightRun (B:=B) ys p).value=ComputedRecipe.totalWeight (B:=B) ys p := by
  simp only [totalWeightRun,sumRun_value,pointFieldRun_value,ComputedRecipe.totalWeight,
    ComputedRecipe.response,decide_eq_true_eq]

theorem totalWeightRun_steps {B O : ℕ} (ys : Fin O→ℚ) (p : Point) :
    (totalWeightRun (B:=B) ys p).steps=B*(O*(3*B+3)+4)+1 := by
  simp [totalWeightRun,sumRun_steps,pointFieldRun_steps]
  ring

def ordinaryCoefficientRun {B O cut : ℕ} (d : OrdinaryResponse.Geometry B O cut)
    (c b : ℚ) : Run ℤ :=
  sumRun B (fun k =>
    let field := pointFieldRun d.ys (ordinary d.a d.mu) k
    ⟨if ProperCross (ordinary d.a d.mu) (frame (frameParameter B k)) (original c) (original b)
      then (if field.value<0 then 1 else -1) else 0,field.steps+2⟩)

theorem ordinaryCoefficientRun_value {B O cut : ℕ} (d : OrdinaryResponse.Geometry B O cut)
    (c b : ℚ) : (ordinaryCoefficientRun d c b).value=ComputedRecipe.ordinaryCoefficient d c b := by
  simp only [ordinaryCoefficientRun,sumRun_value,pointFieldRun_value,
    ComputedRecipe.ordinaryCoefficient,ComputedRecipe.response,decide_eq_true_eq]

theorem ordinaryCoefficientRun_steps {B O cut : ℕ} (d : OrdinaryResponse.Geometry B O cut)
    (c b : ℚ) : (ordinaryCoefficientRun d c b).steps=B*(O*(3*B+3)+5)+1 := by
  simp [ordinaryCoefficientRun,sumRun_steps,pointFieldRun_steps]
  ring

/-- The ordinary columns use their specified source-edge endpoints; the rank
columns use their prototype total weights. All four tables are retained. -/
def weightTablesRun {S gaps B O : ℕ} (g : Geometries S gaps B O)
    (ends : Fin S→ℚ×ℚ) : Run ((List ℤ×List ℤ)×(List (List ℤ)×List (List ℤ))) :=
  let ol := mapRun (fun j : Fin S => ordinaryCoefficientRun (g.ordinaryLeft j).2
    (ends j).1 (ends j).2) (List.finRange S)
  let orr := mapRun (fun j : Fin S => ordinaryCoefficientRun (g.ordinaryRight j).2
    (ends j).2 (ends j).1) (List.finRange S)
  let rl := mapRun (fun j : Fin S => mapRun (fun h : Fin gaps => totalWeightRun (B:=B)
    (g.rankLeft j h).2.ys ((ComputedGeometry.prototypeTable g).rankLeft j h))
    (List.finRange gaps)) (List.finRange S)
  let rr := mapRun (fun j : Fin S => mapRun (fun h : Fin gaps => totalWeightRun (B:=B)
    (g.rankRight j h).2.ys ((ComputedGeometry.prototypeTable g).rankRight j h))
    (List.finRange gaps)) (List.finRange S)
  ⟨((ol.value,orr.value),(rl.value,rr.value)),ol.steps+orr.steps+rl.steps+rr.steps⟩

theorem weightTablesRun_value {S gaps B O : ℕ} (g : Geometries S gaps B O) (ends : Fin S→ℚ×ℚ) :
    (weightTablesRun g ends).value=
      (((List.finRange S).map (fun j => ComputedRecipe.ordinaryCoefficient (g.ordinaryLeft j).2
          (ends j).1 (ends j).2),
        (List.finRange S).map (fun j => ComputedRecipe.ordinaryCoefficient (g.ordinaryRight j).2
          (ends j).2 (ends j).1)),
       ((List.finRange S).map (fun j => (List.finRange gaps).map (fun h =>
          ComputedRecipe.totalWeight (B:=B) (g.rankLeft j h).2.ys
            (ComputedRecipe.leftPoint (g.rankLeft j h).2))),
        (List.finRange S).map (fun j => (List.finRange gaps).map (fun h =>
          ComputedRecipe.totalWeight (B:=B) (g.rankRight j h).2.ys
            (ComputedRecipe.rightPoint (g.rankRight j h).2))))) := by
  simp only [weightTablesRun,mapRun_value,ordinaryCoefficientRun_value,totalWeightRun_value]
  rfl

theorem weightTablesRun_steps {S gaps B O : ℕ} (g : Geometries S gaps B O) (ends : Fin S→ℚ×ℚ) :
    (weightTablesRun g ends).steps=
      2*S*(B*(O*(3*B+3)+5)+2)+2*S*gaps*(B*(O*(3*B+3)+4)+2)+4*S+4 := by
  simp [weightTablesRun,mapRun_steps,totalWeightRun_steps,ordinaryCoefficientRun_steps]
  ring

/-- Uniform polynomial bound on the actual counted weight-table evaluator. -/
theorem weightTablesRun_polynomial {S gaps B O : ℕ} (g : Geometries S gaps B O)
    (ends : Fin S→ℚ×ℚ) (N : ℕ) (hN : 1≤N) (hS : S≤N) (hg : gaps≤N) (hB : B≤N) (hO : O≤N) :
    (weightTablesRun g ends).steps≤64*N^5 := by
  rw [weightTablesRun_steps]
  have hinner : B*(O*(3*B+3)+5)+2≤13*N^3 := by
    have h3 : 3*B+3≤6*N := by omega
    have hOB : O*(3*B+3)≤6*N^2 := by
      have h := Nat.mul_le_mul hO h3
      nlinarith
    have h4 : O*(3*B+3)+5≤11*N^2 := by nlinarith [Nat.one_le_pow 2 N hN]
    have h := Nat.mul_le_mul hB h4
    nlinarith [Nat.one_le_pow 3 N hN]
  have hsg : 2*S*(gaps+1)≤4*N^2 := by
    have h := Nat.mul_le_mul hS (show gaps+1≤2*N by omega)
    nlinarith
  have hh := Nat.mul_le_mul hsg hinner
  have hn5 : N≤N^5 := by simpa only [pow_one] using Nat.pow_le_pow_right hN (by decide : 1≤5)
  nlinarith [Nat.zero_le (2*S*gaps*B)]

/-- One append traverses precisely the old list, retaining all previous
multiplicities instead of recomputing their cumulative values. -/
def appendOneRun {α : Type*} (x : α) : List α→Run (List α)
  | [] => ⟨[x],1⟩
  | y::ys => let tail := appendOneRun x ys; ⟨y::tail.value,tail.steps+1⟩

theorem appendOneRun_value {α : Type*} (x : α) (xs : List α) :
    (appendOneRun x xs).value=xs++[x] := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [appendOneRun,ih]

theorem appendOneRun_steps {α : Type*} (x : α) (xs : List α) :
    (appendOneRun x xs).steps=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [appendOneRun,ih]

def copiesNeededRun (R T w : ℕ) : Run ℕ :=
  if R<T then ⟨(T-R-1)/w+1,5⟩ else ⟨0,1⟩

theorem copiesNeededRun_value (R T w : ℕ) :
    (copiesNeededRun R T w).value=RankCorrection.copiesNeeded R T w := by
  unfold copiesNeededRun RankCorrection.copiesNeeded
  split <;> rfl

theorem copiesNeededRun_steps (R T w : ℕ) : (copiesNeededRun R T w).steps≤5 := by
  unfold copiesNeededRun
  split <;> norm_num

def rankScanRun (slope : ℕ) (weight : ℕ→Run ℕ) : ℕ→Run (ℕ×List ℕ)
  | 0 => ⟨(0,[]),1⟩
  | n+1 =>
    let old := rankScanRun slope weight n
    let w := weight n
    let count := copiesNeededRun old.value.1 (slope*(n+1)) w.value
    let counts := appendOneRun count.value old.value.2
    ⟨(old.value.1+w.value*count.value,counts.value),
      old.steps+w.steps+count.steps+counts.steps+5⟩

theorem rankScanRun_value (slope : ℕ) (weight : ℕ→Run ℕ) (n : ℕ) :
    (rankScanRun slope weight n).value=ComputedRecipe.rankScan slope (fun i => (weight i).value) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rankScanRun,ih,copiesNeededRun_value,appendOneRun_value,ComputedRecipe.rankScan]

theorem rankScanRun_steps (slope : ℕ) (weight : ℕ→Run ℕ) (n c : ℕ)
    (hw : ∀i<n,(weight i).steps≤c) :
    (rankScanRun slope weight n).steps≤n*(c+11)+n^2+1 := by
  induction n with
  | zero => simp [rankScanRun]
  | succ n ih =>
    have hi := ih (fun i h => hw i (by omega))
    have hn := hw n (by omega)
    have hc := copiesNeededRun_steps (rankScanRun slope weight n).value.1 (slope*(n+1)) (weight n).value
    have hl : (rankScanRun slope weight n).value.2.length=n := by
      rw [rankScanRun_value,ComputedRecipe.rankScan_length]
    simp only [rankScanRun,appendOneRun_steps,hl]
    nlinarith

def appendRun {α : Type*} : List α→List α→Run (List α)
  | [], ys => ⟨ys,1⟩
  | x::xs, ys => let tail := appendRun xs ys; ⟨x::tail.value,tail.steps+1⟩

theorem appendRun_value {α : Type*} (xs ys : List α) : (appendRun xs ys).value=xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendRun,ih]

theorem appendRun_steps {α : Type*} (xs ys : List α) : (appendRun xs ys).steps=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendRun,ih]

def productRun {α β : Type*} : List α→List β→Run (List (α×β))
  | [], _ => ⟨[],1⟩
  | x::xs, ys =>
    let row := mapRun (fun y => ⟨(x,y),0⟩) ys
    let tail := productRun xs ys
    let joined := appendRun row.value tail.value
    ⟨joined.value,row.steps+tail.steps+joined.steps+1⟩

theorem productRun_value {α β : Type*} (xs : List α) (ys : List β) :
    (productRun xs ys).value=(xs ×ˢ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [productRun,ih,appendRun_value,mapRun_value,List.product_cons]

theorem productRun_steps {α β : Type*} (xs : List α) (ys : List β) :
    (productRun xs ys).steps=xs.length*(2*ys.length+3)+1 := by
  induction xs with
  | nil => simp [productRun]
  | cons x xs ih => simp [productRun,ih,appendRun_steps,mapRun_steps,mapRun_value]; ring

private theorem list_map_toFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α→β) (xs : List α) : (xs.map f).toFinset=xs.toFinset.image f := by
  ext y
  simp

private theorem list_product_toFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List α) (ys : List β) : ((xs ×ˢ ys)).toFinset=xs.toFinset×ˢys.toFinset := by
  ext ⟨x,y⟩
  simp [List.mem_product]

/-- Materialize exactly the determinant table used by the common radius.
Repeated values are harmless: the following minimum scan does not deduplicate. -/
def determinantTableRun (base proto : List Point) : Run (List ℚ) :=
  let pairs := productRun base base
  let triples := productRun pairs.value proto
  let dets := mapRun (fun t : (Point×Point)×Point => ⟨orient t.1.1 t.1.2 t.2,1⟩) triples.value
  ⟨dets.value,pairs.steps+triples.steps+dets.steps⟩

theorem determinantTableRun_value (base proto : List Point) :
    (determinantTableRun base proto).value.toFinset=
      OrientationPreservation.determinantValues base.toFinset proto.toFinset := by
  simp only [determinantTableRun,mapRun_value,productRun_value,list_map_toFinset,
    list_product_toFinset,OrientationPreservation.determinantValues]

theorem determinantTableRun_length (base proto : List Point) :
    (determinantTableRun base proto).value.length=base.length^2*proto.length := by
  simp only [determinantTableRun,mapRun_value,productRun_value,List.length_map,List.length_product]
  ring

theorem determinantTableRun_steps (base proto : List Point) :
    (determinantTableRun base proto).steps=
      4*base.length^2*proto.length+5*base.length^2+3*base.length+3 := by
  simp [determinantTableRun,mapRun_steps,mapRun_value,productRun_steps,productRun_value,List.length_product]
  ring

def orientationMarginRun (base proto : List Point) : Run ℚ :=
  let dets := determinantTableRun base proto
  let nz := filterRun (fun x : ℚ => ⟨decide (x≠0),1⟩) dets.value
  let vals := mapRun (fun x : ℚ => ⟨|x|,1⟩) nz.value
  let result := minRun vals.value
  ⟨result.value,dets.steps+nz.steps+vals.steps+result.steps⟩

theorem orientationMarginRun_value (base proto : List Point) :
    (orientationMarginRun base proto).value=
      OrientationPreservation.orientationMargin base.toFinset proto.toFinset := by
  simp only [orientationMarginRun,minRun_value,mapRun_value,filterRun_value,
    list_map_toFinset,List.toFinset_filter,decide_eq_true_eq,determinantTableRun_value,
    OrientationPreservation.orientationMargin,OrientationPreservation.positiveMargins]

theorem orientationMarginRun_steps (base proto : List Point) :
    (orientationMarginRun base proto).steps≤
      10*base.length^2*proto.length+5*base.length^2+3*base.length+6 := by
  have hf : ((determinantTableRun base proto).value.filter (fun x : ℚ => decide (x≠0))).length≤
      base.length^2*proto.length := by
    simpa only [determinantTableRun_length] using List.length_filter_le
      (fun x : ℚ => decide (x≠0)) (determinantTableRun base proto).value
  simp only [orientationMarginRun,filterRun_steps,mapRun_steps,minRun_steps,mapRun_value,
    filterRun_value,List.length_map,List.map_const',List.sum_replicate,smul_eq_mul,
    Nat.mul_one,determinantTableRun_steps,determinantTableRun_length]
  nlinarith

def finiteMarginRun (proto : List Point) (f : Point→Run ℚ) : Run ℚ :=
  let vals := mapRun f proto
  let result := minRun vals.value
  ⟨result.value,vals.steps+result.steps⟩

theorem finiteMarginRun_value (proto : List Point) (f : Point→Run ℚ) :
    (finiteMarginRun proto f).value=
      OrientationPreservation.finiteMargin proto.toFinset (fun p => (f p).value) := by
  simp only [finiteMarginRun,minRun_value,mapRun_value,list_map_toFinset,
    OrientationPreservation.finiteMargin]

theorem finiteMarginRun_steps (proto : List Point) (f : Point→Run ℚ) :
    (finiteMarginRun proto f).steps=(proto.map (fun p => (f p).steps)).sum+3*proto.length+2 := by
  simp [finiteMarginRun,mapRun_steps,minRun_steps,mapRun_value]
  omega

/-- Evaluate the base-budget sum by an actual list recursion. -/
def listSumRun {α β : Type*} [AddCommMonoid β] (f : α→Run β) : List α→Run β
  | [] => ⟨0,1⟩
  | x::xs => let head := f x; let tail := listSumRun f xs
            ⟨head.value+tail.value,head.steps+tail.steps+2⟩

theorem listSumRun_value {α β : Type*} [AddCommMonoid β] (f : α→Run β) (xs : List α) :
    (listSumRun f xs).value=(xs.map (fun x => (f x).value)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSumRun,ih]

theorem listSumRun_steps {α β : Type*} [AddCommMonoid β] (f : α→Run β) (xs : List α) :
    (listSumRun f xs).steps=(xs.map (fun x => (f x).steps)).sum+2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSumRun,ih]; omega

/-- A single common radius, computed before insertion. The base list must
contain each base point once so the budget sum agrees exactly. -/
def radiusRun (base proto : List Point) : Run ℚ :=
  let orient := orientationMarginRun base proto
  let cap := finiteMarginRun proto (fun p => ⟨-phi p,1⟩)
  let height := finiteMarginRun proto (fun p => ⟨2-|p.2|,1⟩)
  let budget := listSumRun (fun p : Point => ⟨|p.1|+|p.2|,1⟩) base
  ⟨min (1/4) (min (cap.value/8) (min height.value (orient.value/(8*(1+2*budget.value))))),
    orient.steps+cap.steps+height.steps+budget.steps+9⟩

theorem radiusRun_value (base proto : List Point) (hb : base.Nodup) :
    (radiusRun base proto).value=
      OrientationPreservation.constructionRadius base.toFinset proto.toFinset := by
  have hs : (base.map (fun p => |p.1|+|p.2|)).sum=∑p∈base.toFinset,(|p.1|+|p.2|) := by
    exact (List.sum_toFinset _ hb).symm
  simp only [radiusRun,orientationMarginRun_value,finiteMarginRun_value,listSumRun_value,hs,
    OrientationPreservation.constructionRadius,OrientationPreservation.capMargin,
    OrientationPreservation.heightMargin,OrientationPreservation.orientationRadius,
    OrientationPreservation.baseBudget]

theorem radiusRun_steps (base proto : List Point) :
    (radiusRun base proto).steps≤10*base.length^2*proto.length+
      5*base.length^2+6*base.length+8*proto.length+20 := by
  have ho := orientationMarginRun_steps base proto
  simp only [radiusRun,finiteMarginRun_steps,listSumRun_steps,List.map_const',List.sum_replicate,
    smul_eq_mul,Nat.mul_one]
  omega

theorem radiusRun_polynomial (base proto : List Point) (N : ℕ)
    (hN : 1≤N) (hb : base.length≤N) (hp : proto.length≤N) :
    (radiusRun base proto).steps≤49*N^3 := by
  apply (radiusRun_steps base proto).trans
  have h2 := Nat.pow_le_pow_left hb 2
  have h3 := Nat.mul_le_mul h2 hp
  have hn2 : N^2≤N^3 := Nat.pow_le_pow_right hN (by decide : 2≤3)
  have hn3 : N≤N^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hN (by decide : 1≤3)
  nlinarith [Nat.one_le_pow 3 N hN]

private theorem sum_abs_int {α : Type*} [Fintype α] (f : α→ℤ) (c : ℤ)
    (h : ∀x, |f x|≤c) : |∑x,f x|≤Fintype.card α*c := by
  calc
    _ ≤ ∑x,|f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_ : α,c := Finset.sum_le_sum (fun x _ => h x)
    _ = _ := by simp

/-- Intermediate row sums and total response weights have polynomial integer
magnitude, independently of coordinate denominators or geometric validity. -/
theorem pointFieldRun_abs {B O : ℕ} (ys : Fin O→ℚ) (p : Point) (k : Fin B) :
    |(pointFieldRun ys p k).value|≤(O:ℤ)*B := by
  rw [pointFieldRun_value]
  unfold ComputedRecipe.pointField
  have hs (j : Fin O) : |∑i : Fin B,
      if ProperCross p (frame (frameParameter B k)) (original (ys j)) (frame (frameParameter B i))
        then ComputedRecipe.spin (i,j) else 0|≤(B:ℤ) := by
    have hh := sum_abs_int (fun i : Fin B =>
      if ProperCross p (frame (frameParameter B k)) (original (ys j)) (frame (frameParameter B i))
        then ComputedRecipe.spin (i,j) else 0) 1 (fun i => by
          unfold ComputedRecipe.spin
          split_ifs <;> norm_num)
    simpa using hh
  simpa using sum_abs_int _ (B:ℤ) hs

theorem totalWeightRun_abs {B O : ℕ} (ys : Fin O→ℚ) (p : Point) :
    |(totalWeightRun (B:=B) ys p).value|≤(B:ℤ) := by
  rw [totalWeightRun_value]
  unfold ComputedRecipe.totalWeight
  have hh := sum_abs_int (fun k : Fin B => if ComputedRecipe.response ys p k then 1 else -1) 1
    (fun k => by split_ifs <;> norm_num)
  simpa using hh

theorem ordinaryCoefficientRun_abs {B O cut : ℕ} (d : OrdinaryResponse.Geometry B O cut)
    (c b : ℚ) : |(ordinaryCoefficientRun d c b).value|≤(B:ℤ) := by
  rw [ordinaryCoefficientRun_value]
  unfold ComputedRecipe.ordinaryCoefficient
  have hh := sum_abs_int (fun k : Fin B =>
    if ProperCross (ordinary d.a d.mu) (frame (frameParameter B k)) (original c) (original b)
      then (if ComputedRecipe.response d.ys (ordinary d.a d.mu) k then 1 else -1) else 0) 1
    (fun k => by split_ifs <;> norm_num)
  simpa using hh

/-- Every cached cumulative value is bounded even when a scanned weight is
zero; no positivity assumption is hidden in this upper bound. -/
theorem rankScanRun_cumulative_bound (slope B n : ℕ) (weight : ℕ→Run ℕ)
    (hw : ∀i<n,(weight i).value≤B) :
    (rankScanRun slope weight n).value.1<slope*n+B+1 := by
  rw [rankScanRun_value,ComputedRecipe.rankScan_eq]
  change RankCorrection.cumulative slope (fun i => (weight i).value) n<slope*n+B+1
  induction n with
  | zero => simp [RankCorrection.cumulative]
  | succ n ih =>
    have hi := ih (fun i h => hw i (by omega))
    have hstep := RankCorrection.step_overshoot
      (RankCorrection.cumulative slope (fun i => (weight i).value) n)
      (slope*(n+1)) (weight n).value (B+1) (by have hh := hw n (by omega); omega)
      (by nlinarith)
    simpa only [RankCorrection.cumulative,Nat.add_assoc] using hstep

#print axioms pointFieldRun_abs
#print axioms totalWeightRun_abs
#print axioms ordinaryCoefficientRun_abs
#print axioms rankScanRun_cumulative_bound

#print axioms weightTablesRun_value
#print axioms ordinaryCoefficientRun_value
#print axioms ordinaryCoefficientRun_steps
#print axioms productRun_value
#print axioms productRun_steps
#print axioms determinantTableRun_value
#print axioms determinantTableRun_steps
#print axioms orientationMarginRun_value
#print axioms orientationMarginRun_steps
#print axioms finiteMarginRun_value
#print axioms finiteMarginRun_steps
#print axioms radiusRun_value
#print axioms radiusRun_steps
#print axioms radiusRun_polynomial

#print axioms sumRun_value
#print axioms sumRun_steps
#print axioms mapRun_value
#print axioms mapRun_steps
#print axioms filterRun_value
#print axioms filterRun_steps
#print axioms minRun_value
#print axioms minRun_steps
#print axioms pointFieldRun_value
#print axioms pointFieldRun_steps
#print axioms totalWeightRun_value
#print axioms totalWeightRun_steps
#print axioms weightTablesRun_steps
#print axioms weightTablesRun_polynomial
#print axioms rankScanRun_value
#print axioms rankScanRun_steps

end Q4.Candidate.ConstructionResources
