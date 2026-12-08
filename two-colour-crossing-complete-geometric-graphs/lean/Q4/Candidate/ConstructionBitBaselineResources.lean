import Q4.Candidate.ConstructionBitBaseline

/-! Compositional storage and bit-execution bounds for the fixed baseline.
Every budget below is an explicit polynomial (only sums, products, and fixed
powers); no budget is attached to an unevaluated native arithmetic function. -/
namespace Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteClassEnergy
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProposedPalette

theorem addRun_bound2 {x y : Run SignedWord} {K J : ℕ}
    (hx : Bounded x K) (hy : Bounded y J) : Bounded (addRun x y) (joinBudget (K+J)) :=
  addRun_bounded x y _ (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_left _ _))
theorem subRun_bound2 {x y : Run SignedWord} {K J : ℕ}
    (hx : Bounded x K) (hy : Bounded y J) : Bounded (subRun x y) (joinBudget (K+J)) :=
  subRun_bounded x y _ (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_left _ _))
theorem minRun_bound2 {x y : Run SignedWord} {K J : ℕ}
    (hx : Bounded x K) (hy : Bounded y J) : Bounded (minRun x y) (joinBudget (K+J)) :=
  minRun_bounded x y _ (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_left _ _))
theorem mulRun_bound2 {x y : Run SignedWord} {K J : ℕ}
    (hx : Bounded x K) (hy : Bounded y J) : Bounded (mulRun x y) (mulBudget (K+J)) :=
  mulRun_bounded x y _ (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_left _ _))
theorem charge_bounded {r : Run SignedWord} {K n T : ℕ}
    (h : Bounded r K) (hn : n≤T) : Bounded (charge r n) (K+T+1) := by
  have hw := h.1; have ht := h.2
  constructor <;> dsimp [charge] <;> omega
theorem zeroRun_bounded : Bounded zeroRun 1 := ⟨by decide,by decide⟩
theorem pureInt_bounded {r : Run SignedWord} {K : ℕ} (h : Bounded r K) :
    Bounded (pureInt r.result) (K+1) := by
  constructor
  · exact h.1.trans (Nat.le_succ K)
  · change 1≤K+1; omega
theorem twiceRun_bounded {r : Run SignedWord} {K : ℕ} (h : Bounded r K) :
    Bounded (twiceRun r) (joinBudget K) := by
  have hw := addWord_width r.result r.result
  have ht := addWord_steps r.result r.result
  dsimp only [Bounded,twiceRun,joinBudget]
  constructor <;> nlinarith [h.1,h.2]

def pairBudget (N K : ℕ) : ℕ := loopBudget N (loopBudget N K)
def innerBudget (N K : ℕ) : ℕ := pairBudget N (K+2*N+2)

theorem atomColors_bounded {O B P : ℕ} (s : PointStore) (e f : Edge O B P)
    (c d : Run Bool) (A C D : ℕ) (ha : Bounded (atomRun s e f c.result d.result) A)
    (hc : c.steps≤C) (hd : d.steps≤D) :
    Bounded (atomColors s e f c d) (A+(C+D)+1) := by
  exact charge_bounded ha (Nat.add_le_add hc hd)

def gridBudget (N A C T : ℕ) : ℕ :=
  joinBudget (2*pairBudget N (pairBudget N (A+2*C+2*T+4*N+10)))

theorem gridRun_resources {O B P : ℕ} (s : PointStore)
    (tau : Fin B×Fin P→Run Bool) (xi : Fin B×Fin O→Run Bool)
    (N A C T : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ha : ∀e f c d,Bounded (atomRun (O:=O) (B:=B) (P:=P) s e f c d) A)
    (hc : ∀x,(xi x).steps≤C) (ht : ∀t,(tau t).steps≤T) :
    Bounded (gridRun s tau xi) (gridBudget N A C T) := by
  let K := A+2*C+2*T+4*N+10
  have hu : Bounded (pairSum B O (fun x => pairSum B P
      (fun t => atomColors s (.inl x) (CompleteClassEnergy.T t) (xi x) (tau t)))) (pairBudget N (pairBudget N K)) := by
    apply pairSum_bounded B O N _ hB hO
    intro x
    apply pairSum_bounded B P N _ hB hP
    intro t
    exact (atomColors_bounded s _ _ _ _ A C T (ha _ _ _ _) (hc x) (ht t)).mono (by dsimp [K]; omega)
  have hm : Bounded (pairSum B O (fun x => pairSum B O
      (fun y => monoRun x y (xi x) (xi y)))) (pairBudget N (pairBudget N K)) := by
    apply pairSum_bounded B O N _ hB hO
    intro x
    apply pairSum_bounded B O N _ hB hO
    intro y
    have hb := unaryCompare_steps x.1.val y.1.val
    have ho := unaryCompare_steps x.2.val y.2.val
    have hcx := hc x; have hcy := hc y
    have hx := x.1.isLt; have hy := y.1.isLt
    have hx' := x.2.isLt; have hy' := y.2.isLt
    dsimp only [Bounded,monoRun]
    constructor
    · split_ifs <;> dsimp [K] <;> simp [signedOne,signedZero,SignedWord.width]
    · dsimp [K]; omega
  simpa only [gridRun,gridBudget,two_mul,K] using addRun_bound2 hu hm

theorem flipRun_steps {B O : ℕ} (v x : Fin B×Fin O) (N C : ℕ)
    (hB : B≤N) (hO : O≤N) (hc : (canonicalRun x).steps≤C) :
    (flipRun v x).steps≤C+4*N+6 := by
  have hb := unaryCompare_steps x.1.val v.1.val
  have ho := unaryCompare_steps x.2.val v.2.val
  have hx := x.1.isLt; have hv := v.1.isLt
  have hx' := x.2.isLt; have hv' := v.2.isLt
  dsimp only [flipRun]
  omega

def phaseBudget (N A C T : ℕ) : ℕ :=
  let G := gridBudget N A (C+4*N+6) T
  joinBudget (G+pairBudget N (joinBudget (1+joinBudget (G+(G+1)))))

theorem phaseRun_resources {O B P : ℕ} (s : PointStore) (tau : Fin B×Fin P→Run Bool)
    (N A C T : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ha : ∀e f c d,Bounded (atomRun (O:=O) (B:=B) (P:=P) s e f c d) A)
    (hc : ∀x : Fin B×Fin O,(canonicalRun x).steps≤C) (ht : ∀t,(tau t).steps≤T) :
    Bounded (phaseRun (O:=O) s tau) (phaseBudget N A C T) := by
  have hi := gridRun_resources s tau (canonicalRun (O:=O)) N A (C+4*N+6) T hO hB hP ha
    (fun x => (hc x).trans (by omega)) ht
  have hf (v : Fin B×Fin O) := gridRun_resources s tau (flipRun v) N A (C+4*N+6) T hO hB hP ha
    (fun x => flipRun_steps v x N C hB hO (hc x)) ht
  exact addRun_bound2 hi (pairSum_bounded B O N _ hB hO _ (fun v =>
    minRun_bound2 zeroRun_bounded (subRun_bound2 (hf v) (pureInt_bounded hi))))

def fanTwiceBudget (N A T : ℕ) : ℕ := pairBudget N (pairBudget N (A+(T+T)+1))
theorem fanTwiceRun_resources {O B P : ℕ} (s : PointStore) (tau : Fin B×Fin P→Run Bool)
    (N A T : ℕ) (hB : B≤N) (hP : P≤N)
    (ha : ∀e f c d,Bounded (atomRun (O:=O) (B:=B) (P:=P) s e f c d) A)
    (ht : ∀t,(tau t).steps≤T) :
    Bounded (fanTwiceRun (O:=O) s tau) (fanTwiceBudget N A T) := by
  apply pairSum_bounded B P N _ hB hP
  intro t
  apply pairSum_bounded B P N _ hB hP
  intro u
  exact atomColors_bounded s _ _ _ _ A T T (ha _ _ _ _) (ht t) (ht u)

def unaryBudget (N A R T : ℕ) : ℕ :=
  joinBudget (innerBudget N (A+R+2)+pairBudget N (A+(1+T)+1))

theorem coreUnaryRun_resources {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (tau : Fin B×Fin P→Run Bool) (e : Inner O) (c : Bool)
    (N A R T : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ha : ∀e f c d,Bounded (atomRun (O:=O) (B:=B) (P:=P) s e f c d) A)
    (hp : ∀e : Inner O,(paletteRead sites e).steps≤R) (ht : ∀t,(tau t).steps≤T) :
    Bounded (coreUnaryRun s sites tau e c) (unaryBudget N A R T) := by
  apply addRun_bound2
  · apply innerSum_bounded O N _ hO
    intro f
    apply (charge_bounded (K:=A+1) (T:=R) ?_ (hp f)).mono (by omega)
    split_ifs
    · exact (ha _ _ _ _).mono (by omega)
    · exact zeroRun_bounded.mono (by omega)
  · apply pairSum_bounded B P N _ hB hP
    intro t
    exact atomColors_bounded s _ _ _ _ A 1 T (ha _ _ _ _) (by rfl) (ht t)

def coreBudget (N A R T : ℕ) : ℕ :=
  let cc := innerBudget N (innerBudget N (A+2*R+2))
  let ct := innerBudget N (pairBudget N (A+(1+T)+1)+R+2)
  let free := innerBudget N (joinBudget (unaryBudget N A R T+unaryBudget N A R T)+R+2)
  joinBudget (joinBudget (cc+joinBudget ct)+joinBudget free)

theorem coreTwiceRun_resources {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (tau : Fin B×Fin P→Run Bool)
    (N A R T : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ha : ∀e f c d,Bounded (atomRun (O:=O) (B:=B) (P:=P) s e f c d) A)
    (hp : ∀e : Inner O,(paletteRead sites e).steps≤R) (ht : ∀t,(tau t).steps≤T) :
    Bounded (coreTwiceRun (O:=O) s sites tau) (coreBudget N A R T) := by
  apply addRun_bound2
  · apply addRun_bound2
    · apply innerSum_bounded O N _ hO
      intro e
      apply innerSum_bounded O N _ hO
      intro f
      apply (charge_bounded (K:=A+1) (T:=2*R) ?_ ?_).mono (by omega)
      · split_ifs
        · exact (ha _ _ _ _).mono (by omega)
        · exact zeroRun_bounded.mono (by omega)
      · have he := hp e; have hf := hp f; omega
    · apply twiceRun_bounded
      apply innerSum_bounded O N _ hO
      intro e
      apply (charge_bounded (K:=pairBudget N (A+(1+T)+1)+1) (T:=R) ?_ (hp e)).mono (by omega)
      split_ifs
      · apply Bounded.mono _ (Nat.le_succ _)
        apply pairSum_bounded B P N _ hB hP
        intro t
        exact atomColors_bounded s _ _ _ _ A 1 T (ha _ _ _ _) (by rfl) (ht t)
      · exact zeroRun_bounded.mono (by omega)
  · apply twiceRun_bounded
    apply innerSum_bounded O N _ hO
    intro e
    apply (charge_bounded (K:=joinBudget (unaryBudget N A R T+unaryBudget N A R T)+1) (T:=R) ?_ (hp e)).mono (by omega)
    split_ifs
    · exact zeroRun_bounded.mono (by omega)
    · exact (minRun_bound2
        (coreUnaryRun_resources s sites tau e false N A R T hO hB hP ha hp ht)
        (coreUnaryRun_resources s sites tau e true N A R T hO hB hP ha hp ht)).mono (by omega)

def halfBudget (N : ℕ) : ℕ := loopBudget N 1+N+2

theorem halfRun_resources (n N : ℕ) (hn : n≤N) :
    Bounded (halfRun n) (halfBudget N) := by
  have hh := halfUnary_steps n
  have hr : (halfUnary n).result≤N := by rw [halfUnary_result]; exact (Nat.div_le_self _ _).trans hn
  exact (charge_bounded (natRun_bounded _ N hr) (T:=N+1) (by omega)).mono (by dsimp [halfBudget]; omega)

def knownBudget (N : ℕ) : ℕ :=
  let H := halfBudget N
  mulBudget (mulBudget (mulBudget (H+H)+H)+H)+5

theorem knownFourRun_resources (n N : ℕ) (hn : n≤N) :
    Bounded (knownFourRun n) (knownBudget N) := by
  have h1 : n.pred≤N := (Nat.pred_le n).trans hn
  have h2 : n.pred.pred≤N := (Nat.pred_le _).trans h1
  have h3 : n.pred.pred.pred≤N := (Nat.pred_le _).trans h2
  exact (charge_bounded
    (mulRun_bound2 (mulRun_bound2 (mulRun_bound2 (halfRun_resources n N hn)
      (halfRun_resources n.pred N h1)) (halfRun_resources n.pred.pred N h2))
      (halfRun_resources n.pred.pred.pred N h3)) (le_refl 4)).mono (by dsimp [knownBudget]; omega)

def baselineWithBudget (N A R C T : ℕ) : ℕ :=
  let p := joinBudget (joinBudget (phaseBudget N A C T))
  let f := joinBudget (fanTwiceBudget N A T)
  let c := joinBudget (coreBudget N A R T)
  let k := knownBudget N
  joinBudget (joinBudget (joinBudget (joinBudget (p+f)+k)+c)+k)

theorem baselineWith_resources {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (tau : Fin B×Fin P→Run Bool) (D N A R C T : ℕ)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (hD : D≤N)
    (ha : ∀e f c d,Bounded (atomRun (O:=O) (B:=B) (P:=P) s e f c d) A)
    (hp : ∀e : Inner O,(paletteRead sites e).steps≤R)
    (hc : ∀x : Fin B×Fin O,(canonicalRun x).steps≤C) (ht : ∀t,(tau t).steps≤T) :
    Bounded (baselineWith (O:=O) s sites tau D) (baselineWithBudget N A R C T) := by
  exact addRun_bound2 (addRun_bound2 (addRun_bound2 (addRun_bound2
    (twiceRun_bounded (twiceRun_bounded (phaseRun_resources s tau N A C T hO hB hP ha hc ht)))
    (twiceRun_bounded (fanTwiceRun_resources s tau N A T hB hP ha ht)))
    (knownFourRun_resources B N hB))
    (twiceRun_bounded (coreTwiceRun_resources s sites tau N A R T hO hB hP ha hp ht)))
    (knownFourRun_resources D N hD)

/-- An explicit fixed polynomial in the number of unary indices/stored cells
and in the maximum raw coordinate word length. -/
def baselineBudget (N L : ℕ) : ℕ :=
  baselineWithBudget N (4*N+crossingBudget L+11) (4*N+8) (canonicalBudget N) (2*N+3)+
    fanTableBudget N L+1

theorem baselineRun_resources {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (D N L : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N) (hS : S≤N) (hD : D≤N)
    (hs : s.length≤N) (hsite : sites.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    Bounded (baselineRun O B P s sites D) (baselineBudget N L) := by
  have ha (e f : Edge O B P) (c d : Bool) :
      Bounded (atomRun s e f c d) (4*N+crossingBudget L+11) := by
    constructor
    · exact (atomRun_width s e f c d).trans (by omega)
    · exact (atomRun_steps s e f c d L hL hv hw).trans (by omega)
  have hp (e : Inner O) : (paletteRead sites e).steps≤4*N+8 :=
    (paletteRead_steps sites e).trans (by omega)
  have hc (x : Fin B×Fin O) := canonicalRun_steps x N hB hO
  have ht (t : Fin B×Fin P) :
      (fanRead (fanTable (O:=O) (B:=B) (P:=P) s).result t).steps≤2*N+3 :=
    (fanRead_steps s t).trans (by omega)
  exact charge_bounded
    (baselineWith_resources s sites (fun t => fanRead (fanTable (O:=O) (B:=B) (P:=P) s).result t)
      D N _ _ _ _ hO hB hP hD ha hp hc ht)
    (fanTable_steps s N L hB hO hP hs hL hv hw)

end Q4.Candidate.ConstructionBitBaseline

#print axioms Q4.Candidate.ConstructionBitBaseline.gridRun_resources
#print axioms Q4.Candidate.ConstructionBitBaseline.phaseRun_resources
#print axioms Q4.Candidate.ConstructionBitBaseline.coreTwiceRun_resources
#print axioms Q4.Candidate.ConstructionBitBaseline.knownFourRun_resources
#print axioms Q4.Candidate.ConstructionBitBaseline.baselineRun_resources

