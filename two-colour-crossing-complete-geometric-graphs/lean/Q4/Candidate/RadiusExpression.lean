import Q4.Candidate.RawRatExpression
import Q4.Candidate.ConstructionResources

/-! The actual common construction radius as a closed binary-word program.
Zero determinants are replaced by the existing sentinel one, so neither
code generation nor execution needs a native rational filter. -/
namespace Q4.Candidate.RadiusExpression
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.ConvexSeparation
open scoped BigOperators

abbrev ExprPoint := Expr × Expr

def semPoint (xs : List RawRat) (p : ExprPoint) : Point :=
  (semantics xs p.1, semantics xs p.2)

def natCode : ℕ → Expr
  | 0 => .zero
  | n+1 => .app .add (natCode n) .one

theorem natCode_semantics (xs : List RawRat) (n : ℕ) : semantics xs (natCode n)=(n:ℚ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natCode,semantics,Op.eval,ih]

def absCode (e : Expr) : Expr := .neg (.app .min e (.neg e))

theorem absCode_semantics (xs : List RawRat) (e : Expr) : semantics xs (absCode e)=|semantics xs e| := by
  simp only [absCode,semantics,Op.eval]
  by_cases h : 0≤semantics xs e
  · rw [min_eq_right (by linarith),neg_neg,abs_of_nonneg h]
  · rw [min_eq_left (by linarith),abs_of_nonpos (by linarith)]

def orientCode (a b c : ExprPoint) : Expr :=
  .app .sub (.app .mul (.app .sub b.1 a.1) (.app .sub c.2 a.2))
    (.app .mul (.app .sub b.2 a.2) (.app .sub c.1 a.1))

theorem orientCode_semantics (xs : List RawRat) (a b c : ExprPoint) :
    semantics xs (orientCode a b c)=orient (semPoint xs a) (semPoint xs b) (semPoint xs c) := rfl

def capCode (r : ExprPoint) : Expr :=
  .neg (.app .add (.app .add r.1 (natCode 10))
    (.app .div (.app .mul r.2 r.2) (natCode 100)))

def heightCode (r : ExprPoint) : Expr := .app .sub (natCode 2) (absCode r.2)

def baseTerm (p : ExprPoint) : Expr := .app .add (absCode p.1) (absCode p.2)

def baseCode (base : List ExprPoint) : Expr :=
  .app .add .one (.app .mul (natCode 2) (sumExpr (base.map baseTerm)))

def determinantCodes (base proto : List ExprPoint) : List Expr :=
  ((base.product base).product proto).map (fun t => orientCode t.1.1 t.1.2 t.2)

def nonzeroAbsCode (e : Expr) : Expr := .app .nz (absCode e) .one

def marginCode (base proto : List ExprPoint) : Expr :=
  minExpr .one ((determinantCodes base proto).map nonzeroAbsCode)

def radiusCode (base proto : List ExprPoint) : Expr :=
  .app .min (.app .div .one (natCode 4))
    (.app .min (.app .div (minExpr .one (proto.map capCode)) (natCode 8))
      (.app .min (minExpr .one (proto.map heightCode))
        (.app .div (marginCode base proto) (.app .mul (natCode 8) (baseCode base)))))

theorem minRun_fold (qs : List ℚ) : (ConstructionResources.minRun qs).value=qs.foldr Min.min 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ConstructionResources.minRun,ih]

theorem filter_nonzero_min (qs : List ℚ) :
    (qs.map (fun q => if q=0 then 1 else |q|)).foldr Min.min 1=
      ((qs.filter (fun q => decide (q≠0))).map abs).foldr Min.min 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases hq : q=0
    · simp only [List.map_cons,hq,ite_true,List.foldr_cons,List.filter_cons,
        ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ih]
      have hh := ConstructionResources.minRun_le_one ((qs.filter (fun q => decide (q≠0))).map abs)
      rw [minRun_fold] at hh
      exact min_eq_right hh
    · simp [hq,ih]

theorem determinantCodes_semantics (xs : List RawRat) (base proto : List ExprPoint) :
    (determinantCodes base proto).map (semantics xs)=
      (ConstructionResources.determinantTableRun (base.map (semPoint xs)) (proto.map (semPoint xs))).value := by
  simp only [determinantCodes,List.map_map,ConstructionResources.determinantTableRun,
    ConstructionResources.mapRun_value,ConstructionResources.productRun_value]
  simp [SProd.sprod,List.product,List.map_flatMap,List.flatMap_map,List.flatMap_assoc,List.map_map,Function.comp_def,orientCode_semantics]

theorem marginCode_semantics (xs : List RawRat) (base proto : List ExprPoint) :
    semantics xs (marginCode base proto)=
      (ConstructionResources.orientationMarginRun (base.map (semPoint xs)) (proto.map (semPoint xs))).value := by
  simp only [marginCode,minExpr_semantics,semantics,List.map_map,Function.comp_def,
    nonzeroAbsCode,Op.eval,absCode_semantics,abs_eq_zero]
  have hm : (determinantCodes base proto).map (fun x => if semantics xs x=0 then 1 else |semantics xs x|)=
      ((determinantCodes base proto).map (semantics xs)).map (fun q => if q=0 then 1 else |q|) := by
    simp only [List.map_map,Function.comp_def]
  rw [hm,filter_nonzero_min,determinantCodes_semantics]
  simp only [ConstructionResources.orientationMarginRun,ConstructionResources.mapRun_value,
    ConstructionResources.filterRun_value,minRun_fold]

theorem capCode_semantics (xs : List RawRat) (p : ExprPoint) :
    semantics xs (capCode p) = -phi (semPoint xs p) := by
  simp [capCode,semantics,Op.eval,natCode_semantics,phi,semPoint,pow_two]

theorem heightCode_semantics (xs : List RawRat) (p : ExprPoint) :
    semantics xs (heightCode p) = 2-|(semPoint xs p).2| := by
  simp [heightCode,semantics,Op.eval,natCode_semantics,absCode_semantics,semPoint]

theorem baseTerm_semantics (xs : List RawRat) (p : ExprPoint) :
    semantics xs (baseTerm p) = |(semPoint xs p).1|+|(semPoint xs p).2| := by
  simp [baseTerm,semantics,Op.eval,absCode_semantics,semPoint]

theorem baseCode_semantics (xs : List RawRat) (base : List ExprPoint) :
    semantics xs (baseCode base)=1+2*((base.map (semPoint xs)).map (fun p=>|p.1|+|p.2|)).sum := by
  simp [baseCode,semantics,Op.eval,natCode_semantics,sumExpr_semantics,List.map_map,
    Function.comp_def,baseTerm_semantics]

theorem radiusCode_run (xs : List RawRat) (base proto : List ExprPoint) :
    semantics xs (radiusCode base proto)=
      (ConstructionResources.radiusRun (base.map (semPoint xs)) (proto.map (semPoint xs))).value := by
  simp only [radiusCode,semantics,Op.eval,natCode_semantics,marginCode_semantics,
    baseCode_semantics,minExpr_semantics,List.map_map,Function.comp_def,capCode_semantics,
    heightCode_semantics,ConstructionResources.radiusRun,ConstructionResources.finiteMarginRun,
    ConstructionResources.mapRun_value,ConstructionResources.listSumRun_value,minRun_fold]
  norm_num

theorem radiusCode_semantics (xs : List RawRat) (base proto : List ExprPoint)
    (hb : (base.map (semPoint xs)).Nodup) :
    semantics xs (radiusCode base proto)=OrientationPreservation.constructionRadius
      (base.map (semPoint xs)).toFinset (proto.map (semPoint xs)).toFinset := by
  rw [radiusCode_run,ConstructionResources.radiusRun_value _ _ hb]

def rawRadius (xs : List RawRat) (base proto : List ExprPoint) : Run RawRat := eval xs (radiusCode base proto)

theorem rawRadius_valid (xs : List RawRat) (base proto : List ExprPoint)
    (hv : ∀x∈xs,x.Valid) : (rawRadius xs base proto).result.Valid := eval_valid xs hv _

theorem rawRadius_decode (xs : List RawRat) (base proto : List ExprPoint)
    (hv : ∀x∈xs,x.Valid) (hb : (base.map (semPoint xs)).Nodup) :
    (rawRadius xs base proto).result.decode=OrientationPreservation.constructionRadius
      (base.map (semPoint xs)).toFinset (proto.map (semPoint xs)).toFinset := by
  rw [rawRadius,eval_correct xs hv,radiusCode_semantics xs base proto hb]

theorem natCode_budget (L n : ℕ) : budget L (natCode n)=2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natCode,budget,Op.budget,ih]; omega

theorem natCode_nodes (n : ℕ) : nodes (natCode n)=2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natCode,nodes,ih]; omega

theorem absCode_budget (L : ℕ) (e : Expr) : budget L (absCode e)=budget L e := by
  simp [absCode,budget,Op.budget]

theorem absCode_nodes (e : Expr) : nodes (absCode e)=2*nodes e+3 := by
  simp only [absCode,nodes]
  omega

def PointBudget (L K : ℕ) (p : ExprPoint) : Prop := budget L p.1≤K ∧ budget L p.2≤K

def PointNodes (T : ℕ) (p : ExprPoint) : Prop := nodes p.1≤T ∧ nodes p.2≤T

theorem orientCode_budget (L K : ℕ) (a b c : ExprPoint)
    (ha : PointBudget L K a) (hb : PointBudget L K b) (hc : PointBudget L K c) :
    budget L (orientCode a b c)≤8*K+5 := by
  simp only [orientCode,budget,Op.budget]
  rcases ha with ⟨ha1,ha2⟩; rcases hb with ⟨hb1,hb2⟩; rcases hc with ⟨hc1,hc2⟩
  omega

theorem orientCode_nodes (T : ℕ) (a b c : ExprPoint)
    (ha : PointNodes T a) (hb : PointNodes T b) (hc : PointNodes T c) :
    nodes (orientCode a b c)≤8*T+7 := by
  simp only [orientCode,nodes]
  rcases ha with ⟨ha1,ha2⟩; rcases hb with ⟨hb1,hb2⟩; rcases hc with ⟨hc1,hc2⟩
  omega

theorem capCode_budget (L K : ℕ) (p : ExprPoint) (h : PointBudget L K p) :
    budget L (capCode p)≤3*K+224 := by
  simp only [capCode,budget,Op.budget,natCode_budget]
  rcases h with ⟨h1,h2⟩; omega

theorem capCode_nodes (T : ℕ) (p : ExprPoint) (h : PointNodes T p) :
    nodes (capCode p)≤3*T+227 := by
  simp only [capCode,nodes,natCode_nodes]
  rcases h with ⟨h1,h2⟩; omega

theorem heightCode_budget (L K : ℕ) (p : ExprPoint) (h : PointBudget L K p) :
    budget L (heightCode p)≤K+6 := by
  simp only [heightCode,budget,Op.budget,natCode_budget,absCode_budget]
  rcases h with ⟨h1,h2⟩; omega

theorem heightCode_nodes (T : ℕ) (p : ExprPoint) (h : PointNodes T p) :
    nodes (heightCode p)≤2*T+9 := by
  simp only [heightCode,nodes,natCode_nodes,absCode_nodes]
  rcases h with ⟨h1,h2⟩; omega

theorem baseTerm_budget (L K : ℕ) (p : ExprPoint) (h : PointBudget L K p) :
    budget L (baseTerm p)≤2*K+1 := by
  simp only [baseTerm,budget,Op.budget,absCode_budget]
  rcases h with ⟨h1,h2⟩; omega

theorem baseTerm_nodes (T : ℕ) (p : ExprPoint) (h : PointNodes T p) :
    nodes (baseTerm p)≤4*T+7 := by
  simp only [baseTerm,nodes,absCode_nodes]
  rcases h with ⟨h1,h2⟩; omega

theorem baseCode_budget (L K : ℕ) (base : List ExprPoint) (h : ∀p∈base,PointBudget L K p) :
    budget L (baseCode base)≤base.length*(2*K+2)+8 := by
  have hh := sumExpr_budget L (2*K+1) (base.map baseTerm) (by
    intro e he; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he; exact baseTerm_budget L K p (h p hp))
  simp only [List.length_map] at hh
  simp only [baseCode,budget,Op.budget,natCode_budget]
  nlinarith

theorem baseCode_nodes (T : ℕ) (base : List ExprPoint) (h : ∀p∈base,PointNodes T p) :
    nodes (baseCode base)≤base.length*(4*T+8)+9 := by
  have hh := sumExpr_nodes (4*T+7) (base.map baseTerm) (by
    intro e he; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he; exact baseTerm_nodes T p (h p hp))
  simp only [List.length_map] at hh
  simp only [baseCode,nodes,natCode_nodes]
  nlinarith

theorem determinantCodes_length (base proto : List ExprPoint) :
    (determinantCodes base proto).length=base.length^2*proto.length := by
  change (((base ×ˢ base) ×ˢ proto).map (fun t => orientCode t.1.1 t.1.2 t.2)).length=_
  simp only [List.length_map,List.length_product]
  ring

theorem determinantCodes_budget (L K : ℕ) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointBudget L K p) (hp : ∀p∈proto,PointBudget L K p) :
    ∀e∈determinantCodes base proto,budget L e≤8*K+5 := by
  intro e he
  obtain ⟨⟨⟨a,b⟩,c⟩,habc,rfl⟩ := List.mem_map.mp he
  rcases List.mem_product.mp habc with ⟨hab,hc⟩
  rcases List.mem_product.mp hab with ⟨ha,hb'⟩
  exact orientCode_budget L K a b c (hb a ha) (hb b hb') (hp c hc)

theorem determinantCodes_nodes (T : ℕ) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointNodes T p) (hp : ∀p∈proto,PointNodes T p) :
    ∀e∈determinantCodes base proto,nodes e≤8*T+7 := by
  intro e he
  obtain ⟨⟨⟨a,b⟩,c⟩,habc,rfl⟩ := List.mem_map.mp he
  rcases List.mem_product.mp habc with ⟨hab,hc⟩
  rcases List.mem_product.mp hab with ⟨ha,hb'⟩
  exact orientCode_nodes T a b c (hb a ha) (hb b hb') (hp c hc)

theorem marginCode_budget (L K : ℕ) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointBudget L K p) (hp : ∀p∈proto,PointBudget L K p) :
    budget L (marginCode base proto)≤8*K+5 := by
  apply minExpr_budget L (8*K+5) _ _ (by simp [budget])
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  simp only [nonzeroAbsCode,budget,Op.budget,absCode_budget]
  exact max_le (determinantCodes_budget L K base proto hb hp f hf) (by omega)

theorem marginCode_nodes (T : ℕ) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointNodes T p) (hp : ∀p∈proto,PointNodes T p) :
    nodes (marginCode base proto)≤base.length^2*proto.length*(16*T+20)+1 := by
  have hh := minExpr_nodes (16*T+19) .one ((determinantCodes base proto).map nonzeroAbsCode) (by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have hf' := determinantCodes_nodes T base proto hb hp f hf
    simp only [nonzeroAbsCode,nodes,absCode_nodes]
    omega)
  simpa only [marginCode,List.length_map,determinantCodes_length,nodes] using hh

theorem radiusCode_budget (L K : ℕ) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointBudget L K p) (hp : ∀p∈proto,PointBudget L K p) :
    budget L (radiusCode base proto)≤300*(base.length+1)*(K+1) := by
  have hm := marginCode_budget L K base proto hb hp
  have hbase := baseCode_budget L K base hb
  have hc := minExpr_budget L (3*K+224) .one (proto.map capCode) (by simp [budget]) (by
    intro e he; obtain ⟨p,hp',rfl⟩ := List.mem_map.mp he; exact capCode_budget L K p (hp p hp'))
  have hh := minExpr_budget L (K+6) .one (proto.map heightCode) (by simp [budget]) (by
    intro e he; obtain ⟨p,hp',rfl⟩ := List.mem_map.mp he; exact heightCode_budget L K p (hp p hp'))
  simp only [radiusCode,budget,Op.budget,natCode_budget]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> nlinarith

theorem radiusCode_nodes (T : ℕ) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointNodes T p) (hp : ∀p∈proto,PointNodes T p) :
    nodes (radiusCode base proto)≤
      1000*(base.length^2*proto.length+base.length+proto.length+1)*(T+1) := by
  have hm := marginCode_nodes T base proto hb hp
  have hbase := baseCode_nodes T base hb
  have hc := minExpr_nodes (3*T+227) .one (proto.map capCode) (by
    intro e he; obtain ⟨p,hp',rfl⟩ := List.mem_map.mp he; exact capCode_nodes T p (hp p hp'))
  have hh := minExpr_nodes (2*T+9) .one (proto.map heightCode) (by
    intro e he; obtain ⟨p,hp',rfl⟩ := List.mem_map.mp he; exact heightCode_nodes T p (hp p hp'))
  simp only [List.length_map,nodes] at hc hh
  simp only [radiusCode,nodes,natCode_nodes]
  nlinarith [Nat.zero_le (base.length^2*proto.length*T),Nat.zero_le (base.length^2*proto.length),
    Nat.zero_le (base.length*T),Nat.zero_le (proto.length*T)]

/-- Width and bit operations refer to the actual raw, unreduced program.
The point expressions may be input references to previously cached tables. -/
theorem rawRadius_resources (xs : List RawRat) (L K T : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointBudget L K p) (hp : ∀p∈proto,PointBudget L K p)
    (hbn : ∀p∈base,PointNodes T p) (hpn : ∀p∈proto,PointNodes T p) :
    (rawRadius xs base proto).result.width≤300*(base.length+1)*(K+1) ∧
    (rawRadius xs base proto).steps≤
      5000000*(base.length^2*proto.length+base.length+proto.length+1)*(T+1)*
        (xs.length+300*(base.length+1)*(K+1)+1)^2 := by
  have hb' := radiusCode_budget L K base proto hb hp
  have hn := radiusCode_nodes T base proto hbn hpn
  refine ⟨(eval_width xs L hL hv hw _).trans hb',?_⟩
  have hs := (eval_steps xs L hL hv hw (radiusCode base proto)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 5000 hn) (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hb' _) _) 2))
  change (eval xs (radiusCode base proto)).steps≤_
  calc
    _ ≤5000*(1000*(base.length^2*proto.length+base.length+proto.length+1)*(T+1))*
        (xs.length+300*(base.length+1)*(K+1)+1)^2 := hs
    _ = _ := by ring

theorem rawRadius_trace_width (xs : List RawRat) (L K : ℕ) (hL : 1≤L)
    (hv : ∀x∈xs,x.Valid) (hw : ∀x∈xs,x.width≤L) (base proto : List ExprPoint)
    (hb : ∀p∈base,PointBudget L K p) (hp : ∀p∈proto,PointBudget L K p) :
    ∀x∈trace xs (radiusCode base proto),x.width≤300*(base.length+1)*(K+1) := by
  intro x hx
  exact (trace_width xs L hL hv hw _ x hx).trans (radiusCode_budget L K base proto hb hp)

#print axioms radiusCode_semantics
#print axioms rawRadius_valid
#print axioms rawRadius_decode
#print axioms radiusCode_budget
#print axioms radiusCode_nodes
#print axioms rawRadius_resources
#print axioms rawRadius_trace_width
end Q4.Candidate.RadiusExpression
