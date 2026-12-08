import Q4.Candidate.ConstructedReduction
import Mathlib.Data.Nat.Size

/-! Bounds on the actual executable baseline and on the signed integer output
threshold. Every cost bound below is derived from the zero-or-one crossing
atoms; no optimum or assumed baseline bound is supplied as input. -/
namespace Q4.Candidate.ThresholdEncoding
open Q4.Candidate.CompleteDrawing Q4.Candidate.ConvexSeparation
open Q4.Candidate.ProposedPalette Q4.Candidate.ConvexBackground
open scoped BigOperators
set_option maxHeartbeats 1000000

private theorem sum_abs_bound {α : Type*} [Fintype α] (f : α → ℚ) (c : ℚ)
    (h : ∀ x, |f x| ≤ c) : |∑ x, f x| ≤ Fintype.card α*c := by
  calc
    _ ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : α, c := Finset.sum_le_sum (fun x _ => h x)
    _ = _ := by simp

private theorem masked_abs {p : Prop} [Decidable p] {x c : ℚ}
    (hc : 0≤c) (h : |x|≤c) : |if p then x else 0|≤c := by
  split_ifs <;> simp_all

private theorem min_abs {x y c : ℚ} (hx : |x|≤c) (hy : |y|≤c) : |min x y|≤c := by
  rcases le_total x y with h|h
  · simpa [min_eq_left h] using hx
  · simpa [min_eq_right h] using hy

private theorem inner_card (O N : ℕ) (hO : O≤N) : Fintype.card (Inner O)≤N^2 := by
  calc
    _ ≤ Fintype.card (Fin O × Fin O) := Fintype.card_subtype_le _
    _ = O*O := by simp
    _ ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul hO hO

private theorem pair_card (a b N : ℕ) (ha : a≤N) (hb : b≤N) :
    Fintype.card (Fin a × Fin b)≤N^2 := by
  simpa [pow_two] using Nat.mul_le_mul ha hb

private theorem atom_abs {O B P : ℕ} (ys : Fin O→ℚ) (ts : Fin B→ℚ)
    (rs : Fin P→Point) (e f : Edge O B P) (c d : Bool) :
    |ComputedBackground.atom ys ts rs e f c d|≤1 := by
  unfold ComputedBackground.atom
  split_ifs <;> norm_num

private theorem sum_n2 {α : Type*} [Fintype α] (N : ℕ) (f : α→ℚ) (c : ℚ)
    (ha : Fintype.card α≤N^2) (hc : 0≤c) (hf : ∀x, |f x|≤c) :
    |∑x, f x|≤(N:ℚ)^2*c := by
  exact (sum_abs_bound f c hf).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hc)

/-- Bound for every grid colouring, including each colouring obtained by a
single flip. Geometry affects the predicates, but each summand is still 0/1. -/
theorem gridValue_abs_le {O B P : ℕ} (N : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (tau : Fin B×Fin P→Bool) (xi : Fin B×Fin O→Bool) :
    |ComputedBackground.gridValue ys ts rs tau xi|≤2*(N:ℚ)^4 := by
  have hu (x : Fin B×Fin O) (c : Bool) :
      |ComputedBackground.unary ys ts rs tau x c|≤(N:ℚ)^2 := by
    simpa only [ComputedBackground.unary,mul_one] using
      sum_n2 N _ 1 (pair_card B P N hB hP) (by norm_num)
        (fun t => atom_abs ys ts rs (.inl x) (CompleteClassEnergy.T t) c (tau t))
  have hs : |∑x, ComputedBackground.unary ys ts rs tau x (xi x)|≤(N:ℚ)^4 := by
    convert sum_n2 N _ ((N:ℚ)^2) (pair_card B O N hB hO) (by positivity)
      (fun x => hu x (xi x)) using 1; ring
  have hg : |ComputedBackground.gridMono xi|≤(N:ℚ)^4 := by
    have hc : Fintype.card ((Fin B×Fin O)×(Fin B×Fin O))≤N^4 := by
      calc
        _ = (Fintype.card (Fin B×Fin O))^2 := by simp [pow_two]
        _ ≤ (N^2)^2 := Nat.pow_le_pow_left (pair_card B O N hB hO) 2
        _ = _ := by ring
    have hh := sum_abs_bound (fun p : (Fin B×Fin O)×(Fin B×Fin O) =>
      if (p.1.1<p.2.1 ∧ p.1.2<p.2.2) ∧ xi p.1=xi p.2 then (1:ℚ) else 0) 1
      (fun _ => by split_ifs <;> norm_num)
    simp only [mul_one] at hh
    exact hh.trans (by exact_mod_cast hc)
  exact (abs_add_le _ _).trans (by linarith [hs,hg])

theorem phaseValue_abs_le {O B P : ℕ} (N : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) :
    |ComputedBackground.phaseValue ys ts rs|≤6*(N:ℚ)^6 := by
  have hg := gridValue_abs_le N hO hB hP ys ts rs (ComputedBackground.fans ys ts rs)
  have hd (v : Fin B×Fin O) :
      |ComputedBackground.delta ys ts rs (ComputedBackground.fans ys ts rs)
        ComputedBackground.canonical v|≤4*(N:ℚ)^4 := by
    unfold ComputedBackground.delta
    have ht := abs_sub_le (ComputedBackground.gridValue ys ts rs (ComputedBackground.fans ys ts rs)
      (Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v)) 0
      (ComputedBackground.gridValue ys ts rs (ComputedBackground.fans ys ts rs) ComputedBackground.canonical)
    simp only [sub_zero,zero_sub,abs_neg] at ht
    linarith [hg (Q4.SimultaneousFlip.flipOne ComputedBackground.canonical v), hg ComputedBackground.canonical]
  have hm (v : Fin B×Fin O) :
      |min 0 (ComputedBackground.delta ys ts rs (ComputedBackground.fans ys ts rs)
        ComputedBackground.canonical v)|≤4*(N:ℚ)^4 :=
    min_abs (by simp) (hd v)
  have hs := sum_n2 N _ (4*(N:ℚ)^4) (pair_card B O N hB hO) (by positivity) hm
  have hp : (N:ℚ)^4≤(N:ℚ)^6 := pow_le_pow_right₀ (by exact_mod_cast hN) (by omega)
  unfold ComputedBackground.phaseValue
  exact (abs_add_le _ _).trans (by nlinarith [hg ComputedBackground.canonical])

private theorem fanValue_abs_le {O B P : ℕ} (N : ℕ) (hB : B≤N) (hP : P≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) :
    |ComputedBackground.fanValue ys ts rs|≤(N:ℚ)^4 := by
  have hi (t : Fin B×Fin P) :
      |∑u, ComputedBackground.atom ys ts rs (CompleteClassEnergy.T t) (CompleteClassEnergy.T u)
        (ComputedBackground.fans ys ts rs t) (ComputedBackground.fans ys ts rs u)|≤(N:ℚ)^2 := by
    simpa only [mul_one] using sum_n2 N _ 1 (pair_card B P N hB hP) (by norm_num)
      (fun u => atom_abs ys ts rs _ _ _ _)
  have hh := sum_n2 N _ ((N:ℚ)^2) (pair_card B P N hB hP) (by positivity) hi
  unfold ComputedBackground.fanValue
  rw [abs_div]
  norm_num
  nlinarith [sq_nonneg ((N:ℚ)^2)]

/-- The explicit four-floor expression is bounded without using an optimum
certificate or any fact about convex crossings. -/
theorem knownZ_abs_le (a N : ℕ) (ha : a≤N) : |knownZ a|≤(N:ℚ)^4 := by
  have h (j : ℕ) : (((a-j)/2:ℕ):ℚ)≤N := by
    exact_mod_cast (Nat.div_le_self (a-j) 2).trans ((Nat.sub_le a j).trans ha)
  have h0 : ((a/2:ℕ):ℚ)≤N := by simpa using h 0
  have hp := mul_le_mul (mul_le_mul (mul_le_mul h0 (h 1) (by positivity) (by positivity))
    (h 2) (by positivity) (by positivity)) (h 3) (by positivity) (by positivity)
  unfold knownZ
  rw [abs_of_nonneg (by positivity)]
  nlinarith [pow_nonneg (show (0:ℚ)≤N by positivity) 4]

/-- Bounds the complete palette baseline and every free unary minimum,
including all palette--fan terms. -/
theorem baseFloor_abs_le {O B P S : ℕ} (N : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point)
    (site : Fin O→Site S) (tau : Fin B×Fin P→Bool) :
    |ComputedCore.baseFloor ys ts rs site tau|≤4*(N:ℚ)^4 := by
  have hpal (e : Inner O) (bit : Bool) :
      |ComputedCore.paletteCost ys ts rs site e bit|≤(N:ℚ)^2 := by
    simpa only [ComputedCore.paletteCost,mul_one] using sum_n2 N _ 1
      (inner_card O N hO) (by norm_num)
      (fun f => masked_abs (by norm_num) (atom_abs ys ts rs _ _ _ _))
  have hfan (e : Inner O) (bit : Bool) :
      |ComputedCore.fanUnary ys ts rs tau e bit|≤(N:ℚ)^2 := by
    simpa only [ComputedCore.fanUnary,mul_one] using sum_n2 N _ 1
      (pair_card B P N hB hP) (by norm_num) (fun t => atom_abs ys ts rs _ _ _ _)
  have hu (e : Inner O) (bit : Bool) :
      |ComputedCore.unary ys ts rs site tau e bit|≤2*(N:ℚ)^2 :=
    (abs_add_le _ _).trans (by linarith [hpal e bit,hfan e bit])
  have hpp (e : Inner O) :
      |∑f : Inner O, if ComputedCore.chosen site e && ComputedCore.chosen site f then
        ComputedBackground.atom ys ts rs (CompleteClassEnergy.C e) (CompleteClassEnergy.C f)
          (paletteBit site e) (paletteBit site f) else 0|≤(N:ℚ)^2 := by
    simpa only [mul_one] using sum_n2 N _ 1 (inner_card O N hO) (by norm_num)
      (fun f => masked_abs (by norm_num) (atom_abs ys ts rs _ _ _ _))
  have hpps := sum_n2 N _ ((N:ℚ)^2) (inner_card O N hO) (by positivity) hpp
  have hpfs := sum_n2 N (fun e : Inner O => if ComputedCore.chosen site e then
    ComputedCore.fanUnary ys ts rs tau e (paletteBit site e) else 0) ((N:ℚ)^2) (inner_card O N hO) (by positivity)
    (fun e => masked_abs (by positivity) (hfan e (paletteBit site e)))
  have hb : |ComputedCore.baseline ys ts rs site tau|≤2*(N:ℚ)^4 := by
    unfold ComputedCore.baseline
    refine (abs_add_le _ _).trans ?_
    rw [abs_div]
    norm_num
    simp only [Bool.and_eq_true] at hpps
    nlinarith [sq_nonneg ((N:ℚ)^2)]
  have hmins : |∑e : Inner O, if ComputedCore.chosen site e then 0 else
      min (ComputedCore.unary ys ts rs site tau e false)
        (ComputedCore.unary ys ts rs site tau e true)|≤2*(N:ℚ)^4 := by
    have hh := sum_n2 N (fun e : Inner O => if ComputedCore.chosen site e then 0 else
      min (ComputedCore.unary ys ts rs site tau e false)
        (ComputedCore.unary ys ts rs site tau e true)) (2*(N:ℚ)^2)
      (inner_card O N hO) (by positivity) (fun e => by
        split_ifs
        · simp
        · exact min_abs (hu e false) (hu e true))
    convert hh using 1; ring
  exact (abs_add_le _ _).trans (by linarith [hb,hmins])

/-- A uniform bound on the actual rational baseline used by the reduction.
The coordinates and site labelling are unrestricted: only their finite
index counts and the dummy size enter this bound. -/
theorem baseline_abs_le {O B P S : ℕ} (N D : ℕ) (hN : 1≤N)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (hD : D≤N)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S) :
    |ActualReductionValue.baseline ys ts rs site D|≤16*(N:ℚ)^6 := by
  have hphase := phaseValue_abs_le N hN hO hB hP ys ts rs
  have hfan := fanValue_abs_le N hB hP ys ts rs
  have hzb := knownZ_abs_le B N hB
  have hzd := knownZ_abs_le D N hD
  have hcore := baseFloor_abs_le N hO hB hP ys ts rs site (ComputedBackground.fans ys ts rs)
  have hp : (N:ℚ)^4≤(N:ℚ)^6 := pow_le_pow_right₀ (by exact_mod_cast hN) (by omega)
  unfold ActualReductionValue.baseline ComputedBackground.background
  calc
    _ ≤ |ComputedBackground.phaseValue ys ts rs|+|ComputedBackground.fanValue ys ts rs|+
        |knownZ B|+|ComputedCore.baseFloor ys ts rs site (ComputedBackground.fans ys ts rs)|+
        |knownZ D| := by
      let a := ComputedBackground.phaseValue ys ts rs
      let b := ComputedBackground.fanValue ys ts rs
      let c := knownZ B
      let d := ComputedCore.baseFloor ys ts rs site (ComputedBackground.fans ys ts rs)
      let e := knownZ D
      change |a+b+c+d+e|≤|a|+|b|+|c|+|d|+|e|
      linarith [abs_add_le a b, abs_add_le (a+b) c, abs_add_le (a+b+c) d,
        abs_add_le (a+b+c+d) e]
    _ ≤ 16*(N:ℚ)^6 := by linarith [pow_nonneg (show (0:ℚ)≤N by positivity) 6]

private theorem floor_abs_le (r : ℚ) : |(⌊r⌋:ℚ)|≤|r|+1 := by
  apply abs_le.mpr
  constructor
  · linarith [Int.lt_floor_add_one r, neg_abs_le r]
  · linarith [Int.floor_le r, le_abs_self r]

/-- The floor of precisely the rational expression used for the output has
polynomial magnitude, with the original source threshold unrestricted. -/
theorem threshold_natAbs_le {O B P S : ℕ} (N D q H m : ℕ) (k : ℤ)
    (hN : 1≤N) (hO : O≤N) (hB : B≤N) (hP : P≤N) (hD : D≤N)
    (hq : q≤N) (hH : H≤N) (hm : m≤N^2)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S) :
    (⌊ActualReductionValue.baseline ys ts rs site D+
      (q:ℚ)^2*(H:ℚ)^16*((m:ℚ)-k)+(q:ℚ)^2*(H:ℚ)^16/4⌋:ℤ).natAbs
      ≤32*N^20*(k.natAbs+1) := by
  let a : ℚ := ActualReductionValue.baseline ys ts rs site D
  let delta : ℚ := (q:ℚ)^2*(H:ℚ)^16
  have ha : |a|≤16*(N:ℚ)^6 := baseline_abs_le N D hN hO hB hP hD ys ts rs site
  have hd0 : 0≤delta := by dsimp [delta]; positivity
  have hd : delta≤(N:ℚ)^18 := by
    have hq' : (q:ℚ)≤N := by exact_mod_cast hq
    have hH' : (H:ℚ)≤N := by exact_mod_cast hH
    calc
      delta ≤ (N:ℚ)^2*(N:ℚ)^16 := mul_le_mul (pow_le_pow_left₀ (by positivity) hq' 2)
        (pow_le_pow_left₀ (by positivity) hH' 16) (by positivity) (by positivity)
      _ = _ := by ring
  have hN' : (1:ℚ)≤N := by exact_mod_cast hN
  have h6 : (N:ℚ)^6≤(N:ℚ)^20 := pow_le_pow_right₀ hN' (by omega)
  have h18 : (N:ℚ)^18≤(N:ℚ)^20 := pow_le_pow_right₀ hN' (by omega)
  have h1 : (1:ℚ)≤(N:ℚ)^20 := one_le_pow₀ hN'
  have hm' : (m:ℚ)≤(N:ℚ)^2 := by exact_mod_cast hm
  have hmk : |(m:ℚ)-k|≤(N:ℚ)^2+(k.natAbs:ℚ) := by
    have hh := abs_sub_le (m:ℚ) 0 (k:ℚ)
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (show (0:ℚ)≤m by positivity)] at hh
    have hk : |(k:ℚ)|=(k.natAbs:ℚ) := by
      rw [←Int.cast_abs, ←Int.natCast_natAbs]
      rfl
    rw [hk] at hh
    linarith
  have hproduct : |delta*((m:ℚ)-k)|≤(N:ℚ)^20+(N:ℚ)^20*(k.natAbs:ℚ) := by
    rw [abs_mul,abs_of_nonneg hd0]
    calc
      _ ≤ delta*((N:ℚ)^2+(k.natAbs:ℚ)) := mul_le_mul_of_nonneg_left hmk hd0
      _ ≤ (N:ℚ)^18*(N:ℚ)^2+(N:ℚ)^20*(k.natAbs:ℚ) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
          (mul_le_mul_of_nonneg_right (hd.trans h18) (by positivity))
      _ = _ := by ring
  have hquarter : |delta/4|≤(N:ℚ)^20 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hr : |a+delta*((m:ℚ)-k)+delta/4|≤
      18*(N:ℚ)^20+(N:ℚ)^20*(k.natAbs:ℚ) := by
    linarith [abs_add_le a (delta*((m:ℚ)-k)),
      abs_add_le (a+delta*((m:ℚ)-k)) (delta/4)]
  have hfloor := floor_abs_le (a+delta*((m:ℚ)-k)+delta/4)
  have hfinal : |(⌊a+delta*((m:ℚ)-k)+delta/4⌋:ℚ)|≤
      32*(N:ℚ)^20*((k.natAbs:ℚ)+1) := by
    nlinarith [mul_nonneg (pow_nonneg (show (0:ℚ)≤N by positivity) 20)
      (show (0:ℚ)≤k.natAbs by positivity)]
  have habs : ((⌊a+delta*((m:ℚ)-k)+delta/4⌋:ℤ).natAbs:ℚ)=
      |(⌊a+delta*((m:ℚ)-k)+delta/4⌋:ℚ)| := by
    rw [←Int.cast_abs, ←Int.natCast_natAbs]
    rfl
  rw [←habs] at hfinal
  dsimp [a,delta] at hfinal
  exact_mod_cast hfinal

/-- Binary magnitude length; one further bit suffices for the sign. The
right-hand side is linear in the bit lengths of N and |k|+1. -/
theorem natAbs_size_le (K k : ℤ) (N : ℕ)
    (hK : K.natAbs≤32*N^20*(k.natAbs+1)) :
    K.natAbs.size≤5+20*N.size+(k.natAbs+1).size := by
  apply Nat.size_le.mpr
  have hNpow : N^20≤(2^N.size)^20 := Nat.pow_le_pow_left (Nat.lt_size_self N).le 20
  calc
    K.natAbs ≤ 32*N^20*(k.natAbs+1) := hK
    _ ≤ 32*(2^N.size)^20*(k.natAbs+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hNpow)
    _ < 32*(2^N.size)^20*2^(k.natAbs+1).size :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)
    _ = 2^(5+20*N.size+(k.natAbs+1).size) := by
      rw [pow_add,pow_add,←pow_mul]
      simp [Nat.mul_comm]

open Q4.Candidate.ProgramCount Q4.Candidate.ProgramCatalog
open Q4.Candidate.ProgramGeometry Q4.Candidate.ProgramPlacement
open Q4.Candidate.OriginalVertexLayout Q4.Candidate.FreezingParameters
open Q4.Candidate.CatalogTargets Q4.Candidate.CompleteInput
attribute [local irreducible] scale originals frames

/-- The exact parameters of `placed_maxcut_threshold`, on the very same
finite complete drawing and the very same floor threshold, now also include
the magnitude and binary-length bounds. No baseline estimate, source edge
count bound, or q/H bound is a hypothesis of this final interface. -/
theorem placed_maxcut_threshold_encoding (n q D W B : ℕ) (hn : 1≤n)
    (hq : q=2^4*(n+1)) (hWval : W=(scale (n*q))^4)
    (hD : D=512*(n*q)*W) (hBval : B=frames (n*q))
    (hW : 2≤W) (hEven : Even B) (pi : Equiv.Perm (Fin n))
    (p : Placement (ActualRecipe.recipe (amplitude (n*q) (O n q D W)) (increment (O n q D W))
      (by omega) (sitePermutation pi) (geometries n q D W B hW hEven pi))
      (geometries n q D W B hW hEven pi))
    (hframe : ConvexOptimum B (knownZ B)) (hdummy : ConvexOptimum D (knownZ D)) (k : ℤ) :
    let d := ActualRecipe.recipe (amplitude (n*q) (O n q D W)) (increment (O n q D W))
      (by omega) (sitePermutation pi) (geometries n q D W B hW hEven pi)
    let rs := ProgramIndex.points d p.points
    let site := indexedSite (n*q) W D (by omega) (sitePermutation pi)
    let N := O n q D W+B+Fintype.card (Label d (W-1))
    let r : ℚ := ActualReductionValue.baseline (parameter n q D W B) (DoubleCapGrid.frameParameter B) rs site D+
      (q:ℚ)^2*(scale (n*q):ℚ)^16*((SourceSelectedEdges.sourcePairs pi).card-k)+
      (q:ℚ)^2*(scale (n*q):ℚ)^16/4
    let K : ℤ := ⌊r⌋
    K.natAbs≤32*N^20*(k.natAbs+1) ∧
      K.natAbs.size≤5+20*N.size+(k.natAbs+1).size ∧
      ((∃chi : Inner N→Bool,
        (Q4.monoCount (plainPairs (finCoordinates (parameter n q D W B)
          (DoubleCapGrid.frameParameter B) rs)).toList chi:ℤ)≤K) ↔
        ∃psi : Fin n→Bool, k≤(Q4.cutCount (SourceSelectedEdges.sourcePairs pi).toList psi:ℤ)) := by
  let d := ActualRecipe.recipe (amplitude (n*q) (O n q D W)) (increment (O n q D W))
    (show 0<W by omega) (sitePermutation pi) (geometries n q D W B hW hEven pi)
  let P := Fintype.card (Label d (W-1))
  let N := O n q D W+B+P
  have hq1 : 1≤q := by rw [hq]; norm_num; omega
  have hnS : n≤n*q := by nlinarith
  have hqS : q≤n*q := by nlinarith
  have hSO : n*q≤O n q D W := by unfold O; nlinarith
  have hnN : n≤N := (hnS.trans hSO).trans (by dsimp [N]; omega)
  have hqN : q≤N := (hqS.trans hSO).trans (by dsimp [N]; omega)
  have hON : O n q D W≤N := by dsimp [N]; omega
  have hBN : B≤N := by dsimp [N]; omega
  have hPN : P≤N := by dsimp [N]; omega
  have hDN : D≤N := by dsimp [N]; unfold O; omega
  have hHN : scale (n*q)≤N := by
    apply le_trans ?_ hBN
    rw [hBval,frames]
    have hH1 : 1≤scale (n*q) := (by decide : 1≤16).trans (CandidateSize.scale_ge_sixteen _)
    simpa only [pow_one] using Nat.pow_le_pow_right hH1 (by decide : 1≤5)
  have hm : (SourceSelectedEdges.sourcePairs pi).card≤N^2 := by
    calc
      _ ≤ Fintype.card (Fin n×Fin n) := Finset.card_le_univ _
      _ = n^2 := by simp [pow_two]
      _ ≤ N^2 := Nat.pow_le_pow_left hnN 2
  have hN : 1≤N := hn.trans hnN
  have hb := threshold_natAbs_le N D q (scale (n*q)) (SourceSelectedEdges.sourcePairs pi).card k
    hN hON hBN hPN hDN hqN hHN hm (parameter n q D W B) (DoubleCapGrid.frameParameter B)
    (ProgramIndex.points d p.points) (indexedSite (n*q) W D (show 0<W by omega) (sitePermutation pi))
  refine ⟨hb,natAbs_size_le _ _ _ hb,?_⟩
  exact ConstructedReduction.placed_maxcut_threshold n q D W B hn hq hWval hD hBval
    hW hEven pi p hframe hdummy k

/-- A single complete rational instance with all the original coordinate,
point-count and decision guarantees, and now an explicit bit bound for its
actual output threshold as well. The only external mathematical hypothesis
is the same known convex optimum certificate as in the existing theorem. -/
theorem constructed_maxcut_instance_encoding (n : ℕ) (hn : 1≤n)
    (pi : Equiv.Perm (Fin n)) (k : ℤ)
    (hconvex : ∀m, ConvexOptimum m (knownZ m)) :
    ∃(N : ℕ) (coords : Fin N→Point) (K : ℤ),
      N≤3*(2^4270*(n+1)^28)^5 ∧
      Function.Injective coords ∧ GeneralPosition (Finset.univ.image coords) ∧
      (∀v, BinaryPoint (2^17*(2^4270*(n+1)^28)^10) (coords v)) ∧
      K.natAbs≤32*N^20*(k.natAbs+1) ∧
      K.natAbs.size≤5+20*N.size+(k.natAbs+1).size ∧
      ((∃chi : Inner N→Bool, (Q4.monoCount (plainPairs coords).toList chi:ℤ)≤K) ↔
        ∃psi : Fin n→Bool, k≤(Q4.cutCount (SourceSelectedEdges.sourcePairs pi).toList psi:ℤ)) := by
  let q := 2^4*(n+1)
  let W := (scale (n*q))^4
  let D := 512*(n*q)*W
  let B := frames (n*q)
  have hq0 : 0<q := by dsimp [q]; positivity
  have hS : 0<n*q := Nat.mul_pos (by omega) hq0
  have hdim := CatalogTargets.dimensions n q D W B hS rfl rfl rfl
  have hW : 2≤W := hdim.1
  have hEven : Even B := by
    obtain ⟨b,hb⟩ := hdim.2.2.2.2
    exact ⟨4*b,by omega⟩
  let d := ActualRecipe.recipe (amplitude (n*q) (O n q D W)) (increment (O n q D W))
    (show 0<W by omega) (sitePermutation pi) (geometries n q D W B hW hEven pi)
  let P := Fintype.card (Label d (W-1))
  obtain ⟨p,hbase,hproto,hM,hinj,hout,hpoint,hgp,hbit⟩ := complete_fin_input_exists n q D W B hW hEven pi d
  let rs := ProgramIndex.points d p.points
  let coords := finCoordinates (parameter n q D W B) (DoubleCapGrid.frameParameter B) rs
  let site := indexedSite (n*q) W D (show 0<W by omega) (sitePermutation pi)
  let r : ℚ := ActualReductionValue.baseline (parameter n q D W B) (DoubleCapGrid.frameParameter B) rs site D+
    (q:ℚ)^2*(scale (n*q):ℚ)^16*((SourceSelectedEdges.sourcePairs pi).card-k)+
    (q:ℚ)^2*(scale (n*q):ℚ)^16/4
  have hP : (P:ℝ)≤(2:ℝ)^80*((n*q:ℕ)+1:ℝ)^4*(scale (n*q):ℝ)^3 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      ActualCatalogParameters.actual_count n q D W B hS rfl rfl rfl hW hEven pi
  have hsize := CandidateSize.source_polynomial_bounds n q P hn rfl hP
  have hOeq : O n q D W=originals (n*q) := by
    dsimp only [O,D,W]
    unfold originals
    ring
  have hL : encodingBudget n q D W B d*(602*(O n q D W+B)+2719)≤2^17*(2^4270*(n+1)^28)^10 := by
    simpa only [encodingBudget,hOeq,D,W,B,P] using hsize.2
  have hthreshold := placed_maxcut_threshold_encoding n q D W B hn rfl rfl rfl rfl
    hW hEven pi p (hconvex B) (hconvex D) k
  refine ⟨O n q D W+B+P,coords,⌊r⌋,?_,hpoint,hgp,?_,hthreshold⟩
  · simpa only [hOeq,B] using hsize.1
  · intro v
    exact ConstructedReduction.binaryPoint_mono hL (hbit v)

#print axioms constructed_maxcut_instance_encoding

#print axioms placed_maxcut_threshold_encoding

#print axioms threshold_natAbs_le
#print axioms natAbs_size_le

#print axioms gridValue_abs_le
#print axioms phaseValue_abs_le
#print axioms knownZ_abs_le
#print axioms baseFloor_abs_le
#print axioms baseline_abs_le

end Q4.Candidate.ThresholdEncoding
