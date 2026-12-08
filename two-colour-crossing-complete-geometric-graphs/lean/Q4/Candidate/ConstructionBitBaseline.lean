import Q4.Candidate.ConstructionBitBaselineFans

/-! The fixed baseline algorithm on explicit point/site tables. All sums are
structural loops, arithmetic is Boolean-word arithmetic, and fan colours are
materialized once. Native integers and rationals occur only in specifications. -/
namespace Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProposedPalette
open scoped BigOperators

def pureBool (b : Bool) : Run Bool := ⟨b,1⟩
def charge (r : Run SignedWord) (n : ℕ) : Run SignedWord := ⟨r.result,r.steps+n+1⟩
@[simp] theorem charge_decode (r : Run SignedWord) (n : ℕ) : (charge r n).result.decode=r.result.decode := rfl

def atomColors {O B P : ℕ} (s : PointStore) (e f : Edge O B P) (c d : Run Bool) : Run SignedWord :=
  charge (atomRun s e f c.result d.result) (c.steps+d.steps)

def monoRun {B O : ℕ} (x y : Fin B×Fin O) (c d : Run Bool) : Run SignedWord :=
  let b := unaryCompare x.1.val y.1.val
  let o := unaryCompare x.2.val y.2.val
  ⟨if b.result.1 && o.result.1 && (c.result==d.result) then signedOne else signedZero,
    b.steps+o.steps+c.steps+d.steps+4⟩

theorem monoRun_decode {B O : ℕ} (x y : Fin B×Fin O) (c d : Run Bool) :
    (monoRun x y c d).result.decode=
      if (x.1<y.1 ∧ x.2<y.2) ∧ c.result=d.result then 1 else 0 := by
  dsimp only [monoRun]
  simp only [Bool.and_eq_true,beq_iff_eq,(unaryCompare_correct _ _).1,Fin.lt_def]
  split_ifs <;> rfl

def gridRun {O B P : ℕ} (s : PointStore)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Run Bool) : Run SignedWord :=
  addRun
    (pairSum B O (fun x => pairSum B P (fun t => atomColors s (.inl x) (T t) (xi x) (tau t))))
    (pairSum B O (fun x => pairSum B O (fun y => monoRun x y (xi x) (xi y))))

theorem gridRun_decode {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Run Bool) :
    (gridRun s tau xi).result.decode=ConstructionResourcesInteger.gridValue ys ts rs
      (fun t => (tau t).result) (fun x => (xi x).result) := by
  simp only [gridRun,addRun_decode,pairSum_decode,atomColors,charge_decode,
    atomRun_decode s ys ts rs hv hr,monoRun_decode,ConstructionResourcesInteger.gridValue,
    Fintype.sum_prod_type]

def flipRun {B O : ℕ} (v x : Fin B×Fin O) : Run Bool :=
  let b := unaryCompare x.1.val v.1.val
  let o := unaryCompare x.2.val v.2.val
  let c := canonicalRun x
  ⟨if b.result.2 && o.result.2 then !c.result else c.result,b.steps+o.steps+c.steps+4⟩

theorem flipRun_correct {B O : ℕ} (v x : Fin B×Fin O) :
    (flipRun v x).result=Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v x := by
  simp only [flipRun,Q4.SimultaneousFlip.flipOne,canonicalRun_correct,
    Bool.and_eq_true,(unaryCompare_correct _ _).2,Prod.ext_iff,Fin.ext_iff]

def phaseRun {O B P : ℕ} (s : PointStore) (tau : Fin B×Fin P→Run Bool) : Run SignedWord :=
  let ini := gridRun (O:=O) s tau canonicalRun
  let changes := pairSum B O (fun v =>
    minRun zeroRun (subRun (gridRun s tau (flipRun v)) (pureInt ini.result)))
  addRun ini changes

theorem phaseRun_decode {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (tau : Fin B×Fin P→Run Bool) :
    (phaseRun (O:=O) s tau).result.decode=ConstructionResourcesInteger.phaseValue ys ts rs (fun t => (tau t).result) := by
  simp only [phaseRun,addRun_decode,pairSum_decode,minRun_decode,subRun_decode,zeroRun_decode,
    pureInt,gridRun_decode s ys ts rs hv hr,canonicalRun_correct,flipRun_correct,
    ConstructionResourcesInteger.phaseValue]

def fanTwiceRun {O B P : ℕ} (s : PointStore) (tau : Fin B×Fin P→Run Bool) : Run SignedWord :=
  pairSum B P (fun t => pairSum B P (fun u => atomColors (O:=O) s (T t) (T u) (tau t) (tau u)))

theorem fanTwiceRun_decode {O B P : ℕ} (s : PointStore)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs)
    (tau : Fin B×Fin P→Run Bool) :
    (fanTwiceRun (O:=O) s tau).result.decode=ConstructionResourcesInteger.fanTwice ys ts rs (fun t => (tau t).result) := by
  simp only [fanTwiceRun,pairSum_decode,atomColors,charge_decode,
    atomRun_decode s ys ts rs hv hr,ConstructionResourcesInteger.fanTwice]

def coreUnaryRun {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool) : Run SignedWord :=
  addRun
    (innerSum O (fun f =>
      let p := paletteRead sites f
      charge (if p.result.1 then atomRun (B:=B) (P:=P) s (C e) (C f) c p.result.2 else zeroRun) p.steps))
    (pairSum B P (fun t => atomColors s (C e) (T t) (pureBool c) (tau t)))

theorem coreUnaryRun_decode {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs) (hs : SitesRealize sites site)
    (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool) :
    (coreUnaryRun s sites tau e c).result.decode=
      ConstructionResourcesInteger.coreUnary ys ts rs site (fun t => (tau t).result) e c := by
  simp only [coreUnaryRun,addRun_decode,innerSum_decode,pairSum_decode,charge_decode,
    paletteRead_correct sites site hs,ConstructionResourcesInteger.coreUnary,atomColors,pureBool]
  congr 1
  · apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp [atomRun_decode s ys ts rs hv hr]
  · apply Finset.sum_congr rfl
    intro t _
    exact atomRun_decode s ys ts rs hv hr _ _ _ _

def twiceRun (r : Run SignedWord) : Run SignedWord :=
  let v := addWord r.result r.result
  ⟨v.result,r.steps+v.steps+1⟩
@[simp] theorem twiceRun_decode (r : Run SignedWord) : (twiceRun r).result.decode=2*r.result.decode := by
  simp [twiceRun,addWord_decode]; ring

def coreTwiceRun {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (tau : Fin B×Fin P→Run Bool) : Run SignedWord :=
  let cc := innerSum O (fun e => innerSum O (fun f =>
    let p := paletteRead sites e
    let q := paletteRead sites f
    charge (if p.result.1 && q.result.1 then atomRun (B:=B) (P:=P) s (C e) (C f) p.result.2 q.result.2 else zeroRun)
      (p.steps+q.steps)))
  let ct := innerSum O (fun e =>
    let p := paletteRead sites e
    charge (if p.result.1 then pairSum B P (fun t =>
      atomColors s (C e) (T t) (pureBool p.result.2) (tau t)) else zeroRun) p.steps)
  let free := innerSum O (fun e =>
    let p := paletteRead sites e
    charge (if p.result.1 then zeroRun else
      minRun (coreUnaryRun s sites tau e false) (coreUnaryRun s sites tau e true)) p.steps)
  addRun (addRun cc (twiceRun ct)) (twiceRun free)

theorem coreTwiceRun_decode {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs) (hs : SitesRealize sites site)
    (tau : Fin B×Fin P→Run Bool) :
    (coreTwiceRun (O:=O) s sites tau).result.decode=
      ConstructionResourcesInteger.coreTwice ys ts rs site (fun t => (tau t).result) := by
  simp only [coreTwiceRun,addRun_decode,twiceRun_decode,innerSum_decode,charge_decode,
    paletteRead_correct sites site hs,ConstructionResourcesInteger.coreTwice]
  congr 2
  · apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp [atomRun_decode s ys ts rs hv hr]
  · congr 1
    apply Finset.sum_congr rfl
    intro e _
    split_ifs
    · simp only [pairSum_decode,atomColors,charge_decode,pureBool,atomRun_decode s ys ts rs hv hr]
    · rfl
  · congr 1
    funext e
    split_ifs
    · rfl
    · simp only [minRun_decode,coreUnaryRun_decode s sites ys ts rs site hv hr hs]

def halfUnary : ℕ→Run ℕ
  | 0 => ⟨0,1⟩
  | 1 => ⟨0,1⟩
  | n+2 => let r := halfUnary n; ⟨r.result+1,r.steps+2⟩
theorem halfUnary_result (n : ℕ) : (halfUnary n).result=n/2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ => simp only [halfUnary,ih]; omega
theorem halfUnary_steps (n : ℕ) : (halfUnary n).steps≤n+1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => decide
  | more n ih _ => dsimp only [halfUnary]; omega

def halfRun (n : ℕ) : Run SignedWord :=
  let h := halfUnary n
  charge (natRun h.result) h.steps
@[simp] theorem halfRun_decode (n : ℕ) : (halfRun n).result.decode=(n/2:ℕ) := by
  simp [halfRun,halfUnary_result]

def knownFourRun (n : ℕ) : Run SignedWord :=
  charge (mulRun (mulRun (mulRun (halfRun n) (halfRun n.pred))
    (halfRun n.pred.pred)) (halfRun n.pred.pred.pred)) 4
@[simp] theorem knownFourRun_decode (n : ℕ) :
    (knownFourRun n).result.decode=ConstructionResourcesInteger.knownFour n := by
  simp [knownFourRun,ConstructionResourcesInteger.knownFour,Nat.pred_eq_sub_one,Nat.sub_sub]

def baselineWith {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (tau : Fin B×Fin P→Run Bool) (D : ℕ) : Run SignedWord :=
  addRun (addRun (addRun (addRun
    (twiceRun (twiceRun (phaseRun (O:=O) s tau)))
    (twiceRun (fanTwiceRun (O:=O) s tau))) (knownFourRun B))
    (twiceRun (coreTwiceRun (O:=O) s sites tau))) (knownFourRun D)

theorem baselineWith_decode {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs) (hs : SitesRealize sites site)
    (tau : Fin B×Fin P→Run Bool) (D : ℕ) :
    (baselineWith (O:=O) s sites tau D).result.decode=
      ConstructionResourcesInteger.baselineFourWith ys ts rs site (fun t => (tau t).result) D := by
  simp only [baselineWith,addRun_decode,twiceRun_decode,knownFourRun_decode,
    phaseRun_decode s ys ts rs hv hr,fanTwiceRun_decode s ys ts rs hv hr,
    coreTwiceRun_decode s sites ys ts rs site hv hr hs,ConstructionResourcesInteger.baselineFourWith]
  ring

def baselineRun (O B P : ℕ) {S : ℕ} (s : PointStore) (sites : List (Site S)) (D : ℕ) : Run SignedWord :=
  let fans := fanTable (O:=O) (B:=B) (P:=P) s
  charge (baselineWith (O:=O) (B:=B) (P:=P) s sites (fun t => fanRead fans.result t) D) fans.steps

theorem baselineRun_decode {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hr : s.Realizes ys ts rs) (hs : SitesRealize sites site) (D : ℕ) :
    (baselineRun O B P s sites D).result.decode=ConstructionResourcesInteger.baselineFour ys ts rs site D := by
  simp only [baselineRun,charge_decode,baselineWith_decode s sites ys ts rs site hv hr hs,
    fanRead_correct s ys ts rs hv hr,ConstructionResourcesInteger.baselineFour]

end Q4.Candidate.ConstructionBitBaseline

#print axioms Q4.Candidate.ConstructionBitBaseline.gridRun_decode
#print axioms Q4.Candidate.ConstructionBitBaseline.phaseRun_decode
#print axioms Q4.Candidate.ConstructionBitBaseline.coreTwiceRun_decode
#print axioms Q4.Candidate.ConstructionBitBaseline.knownFourRun_decode
#print axioms Q4.Candidate.ConstructionBitBaseline.baselineRun_decode
