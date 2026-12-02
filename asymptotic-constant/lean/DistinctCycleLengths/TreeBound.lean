module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The tree price

Finite sum and real-variable steps of the weighted-tree argument in section 5.
The graph-theoretic marginal identities and the transfer-impedance determinant
remain open formalization steps. The companion TreeIntegral module proves
the integration identities over the positive axis.
-/

public section

namespace DistinctCycleLengths.TreeBound

open Finset

/-- The shifted mean of eigenvalues in the tree generating polynomial. -/
theorem spectralProduct {ι : Type*} (I : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i) {s : ℝ}
    (htrace : ∑ i ∈ I, v i = (I.card : ℝ) + 1 - s) :
    ∏ i ∈ I, v i ≤ Real.exp (1 - s) := by
  calc
    ∏ i ∈ I, v i ≤ ∏ i ∈ I, Real.exp (v i - 1) :=
      Finset.prod_le_prod₀ hv (fun i _ => by simpa using Real.add_one_le_exp (v i - 1))
    _ = Real.exp (∑ i ∈ I, (v i - 1)) := (Real.exp_sum _ _).symm
    _ = _ := by congr 1; rw [Finset.sum_sub_distrib, htrace]; simp; ring

/-- The intermediate arithmetic–geometric mean bound in the weighted-tree
lemma, obtained by applying the exponential estimate to normalized
eigenvalues and then to their common mean. -/
theorem spectralMeanBound {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (v : ι → ℝ) (hv : ∀ i ∈ I, 0 ≤ v i) {s : ℝ}
    (htrace : ∑ i ∈ I, v i = (I.card : ℝ) + 1 - s) :
    let m := ((I.card : ℝ) + 1 - s) / I.card
    (∏ i ∈ I, v i) ≤ m ^ I.card ∧ m ^ I.card ≤ Real.exp (1-s) := by
  classical
  let m := ((I.card : ℝ) + 1 - s) / I.card
  have hk : 0 < (I.card : ℝ) := by exact_mod_cast hI.card_pos
  have hms : m * I.card = (I.card : ℝ) + 1 - s := div_mul_cancel₀ _ hk.ne'
  have hm : 0 ≤ m := div_nonneg (htrace ▸ Finset.sum_nonneg hv) hk.le
  change (∏ i ∈ I, v i) ≤ m ^ I.card ∧ m ^ I.card ≤ _
  constructor
  · rcases hm.eq_or_lt with hz | hpos
    · have hzsum : ∑ i ∈ I, v i = 0 := by rw [htrace, ← hms, ← hz, zero_mul]
      obtain ⟨i, hi⟩ := hI
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hv).mp hzsum i hi
      rw [Finset.prod_eq_zero hi hzero]
      exact pow_nonneg hm _
    · have hs : ∑ i ∈ I, v i/m = (I.card : ℝ) + 1 - 1 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, htrace, ← hms]; field_simp; ring
      have hb := spectralProduct I (fun i => v i/m) (fun i hi => div_nonneg (hv i hi) hm) hs
      rw [Finset.prod_div_distrib, Finset.prod_const, sub_self, Real.exp_zero,
          div_le_one (pow_pos hpos _)] at hb
      exact hb
  · have hsum : ∑ _i ∈ I, m = (I.card : ℝ) + 1 - s := by
      simpa [mul_comm] using hms
    simpa using spectralProduct I (fun _ => m) (fun _ _ => hm) hsum

/-- Conditional on the marginal identity in (i), summing Cauchy--Schwarz
over all cycles gives (ii) including edges outside every cycle. -/
theorem weightedTreeCost {E C : Type*} [Fintype E] [Fintype C] [DecidableEq E]
    (edges : C → Finset E) (x ρ : E → ℝ) (p : C → ℝ)
    (len : C → ℝ) (hlen : ∀ c, len c = ∑ e ∈ edges c, x e)
    (hx : ∀ e, 0 ≤ x e) (hpos : ∀ c, 0 < len c)
    (hp : ∀ c, 0 ≤ p c) (hρ : ∀ c, ∀ e ∈ edges c, 0 < ρ e)
    (hmarg : ∀ e, (∑ c, if e ∈ edges c then p c * x e / len c else 0) = ρ e) :
    (∑ c, p c * (len c / ∑ e ∈ edges c, ρ e)) ≤ ∑ e, x e := by
  classical
  let cost (c : C) (e : E) := if e ∈ edges c then (p c * x e / len c) * (x e / ρ e) else 0
  have perCycle (c : C) : p c * (len c / ∑ e ∈ edges c, ρ e) ≤ ∑ e, cost c e := by
    have hcs := Finset.sq_sum_div_le_sum_sq_div (edges c) x (hρ c)
    rw [← hlen c] at hcs
    calc
      _ = (p c / len c) * (len c ^ 2 / ∑ e ∈ edges c, ρ e) := by
        field_simp [ne_of_gt (hpos c)]
      _ ≤ (p c / len c) * ∑ e ∈ edges c, x e ^ 2 / ρ e :=
        mul_le_mul_of_nonneg_left hcs (div_nonneg (hp c) (hpos c).le)
      _ = ∑ e ∈ edges c, (p c * x e / len c) * (x e / ρ e) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
      _ = _ := by simp [cost]
  have perEdge (e : E) : (∑ c, cost c e) ≤ x e := by
    have h (c : C) : cost c e =
        (if e ∈ edges c then p c * x e / len c else 0) * (x e / ρ e) := by
      by_cases he : e ∈ edges c <;> simp [cost, he]
    simp_rw [h]
    rw [← Finset.sum_mul, hmarg]
    by_cases hz : ρ e = 0
    · simpa [hz] using hx e
    · exact le_of_eq (by field_simp)
  calc
    _ ≤ ∑ c, ∑ e, cost c e := Finset.sum_le_sum (fun c _ => perCycle c)
    _ = ∑ e, ∑ c, cost c e := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun e _ => perEdge e)

noncomputable def candidate (t s : ℝ) : ℝ := Real.exp (1 - s) * max (2 - t / s) 0

noncomputable def treePrice (t : ℝ) : ℝ :=
  sSup (candidate t '' Set.Ici (1 : ℝ))

private theorem priceSet_nonempty (t : ℝ) : (candidate t '' Set.Ici (1 : ℝ)).Nonempty :=
  (Set.nonempty_Ici.image _)


/-- A uniform bound on the candidates, also at negative arguments, allows the
price to be treated as a Borel function on the full real line. -/
theorem candidate_le_treePrice {s t : ℝ} (hs : 1 ≤ s) :
    candidate t s ≤ treePrice t := by
  unfold treePrice
  refine le_csSup ?_ (Set.mem_image_of_mem _ (show s ∈ Set.Ici (1 : ℝ) from hs))
  refine ⟨2 + |t|, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have ha' : 1 ≤ a := ha
  have hpos : 0 ≤ a := by linarith
  have habs : |t / a| ≤ |t| := by
    rw [abs_div, abs_of_nonneg hpos]; exact div_le_self (abs_nonneg _) ha'
  have h1 : Real.exp (1 - a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : max (2-t/a) 0 ≤ 2+|t| :=
    max_le (by linarith [neg_le_abs (t/a)]) (by linarith [abs_nonneg t])
  calc
    _ ≤ 1 * (2+|t|) := mul_le_mul h1 h2 (le_max_right _ _) zero_le_one
    _ = _ := one_mul _

theorem treePrice_antitone : Antitone treePrice := by
  intro x y hxy
  apply csSup_le (priceSet_nonempty y)
  rintro _ ⟨s, hs, rfl⟩
  have hs' : 1 ≤ s := hs
  calc
    candidate y s ≤ candidate x s := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply max_le_max_right
      exact sub_le_sub_left (div_le_div_of_nonneg_right hxy (by linarith)) _
    _ ≤ _ := candidate_le_treePrice hs'

theorem treePrice_nonneg (t : ℝ) : 0 ≤ treePrice t :=
  (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)).trans
    (candidate_le_treePrice (t := t) (le_rfl : (1:ℝ) ≤ 1))

/-- The finite-sum implication used in the proof of the tree-price corollary. -/
theorem priceFromMarginals {C : Type*} [Fintype C] (p len s : C → ℝ)
    {r W : ℝ} (hr : ∑ c, p c = r) (hW : ∑ c, p c * (len c / s c) ≤ W)
    (hp : ∀ c, 0 ≤ p c) (hs : ∀ c, 1 ≤ s c)
    (hexp : ∀ c, p c ≤ Real.exp (1 - s c)) :
    2 * r - W ≤ ∑ c, treePrice (len c) := by
  calc
    _ ≤ 2 * (∑ c, p c) - ∑ c, p c * (len c / s c) := by rw [hr]; linarith
    _ = ∑ c, p c * (2 - len c / s c) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro c _; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro c _
      calc
        _ ≤ p c * max (2 - len c / s c) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hp c)
        _ ≤ candidate (len c) (s c) :=
          mul_le_mul_of_nonneg_right (hexp c) (le_max_right _ _)
        _ ≤ _ := candidate_le_treePrice (hs c)

/-- The supremum in the initial unit interval is attained at the endpoint. -/
theorem treePrice_short {t : ℝ} (ht' : t ≤ 1) :
    treePrice t = 2 - t := by
  apply le_antisymm
  · apply csSup_le (priceSet_nonempty t)
    rintro _ ⟨s, hs, rfl⟩
    have hs' : 1 ≤ s := hs
    have hs0 : 0 < s := by linarith
    have hts : t / s ≤ 1 := (div_le_one hs0).mpr (by linarith)
    have hpoly : 2 - t / s ≤ (2 - t) * s := by
      have h : 0 ≤ (s - t) * (s - 1) := mul_nonneg (by linarith) (by linarith)
      have h' : 0 ≤ (1 - t) * s * (s - 1) :=
        mul_nonneg (mul_nonneg (by linarith) hs0.le) (by linarith)
      rw [sub_div' hs0.ne', div_le_iff₀ hs0]
      nlinarith
    have hscale : s ≤ Real.exp (s - 1) := by simpa using Real.add_one_le_exp (s - 1)
    dsimp [candidate]
    rw [max_eq_left (by linarith : 0 ≤ 2 - t / s)]
    calc
      _ ≤ Real.exp (1-s) * ((2-t) * Real.exp (s-1)) :=
        mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left hscale (by linarith)))
          (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add, show 1 - s + (s - 1) = 0 by ring, Real.exp_zero, mul_one]
  · have h := candidate_le_treePrice (t := t) (le_rfl : (1 : ℝ) ≤ 1)
    simpa [candidate, max_eq_left (by linarith : 0 ≤ 2 - t)] using h


/-- Parametrization of the tail of the price. The maximizing parameter is
`a`; the supporting-line inequality for the exponential suffices. -/
theorem treePrice_tail {a : ℝ} (ha : 1 ≤ a) :
    treePrice (2 * a ^ 2 / (a + 1)) = 2 / (a + 1) * Real.exp (1 - a) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have scale : 0 ≤ 2 / (a + 1) := by positivity
  apply le_antisymm
  · apply csSup_le (priceSet_nonempty _)
    rintro _ ⟨s, hs, rfl⟩
    have hs' : 1 ≤ s := hs
    have hs0 : 0 < s := by linarith
    have halg : 2 - (2 * a^2 / (a + 1)) / s ≤ (2 / (a+1)) * (s-a+1) := by
      calc
        _ = (2 * ((a+1)*s-a^2)) / ((a+1)*s) := by
          field_simp [ha1.ne', hs0.ne']
        _ ≤ _ := by
          apply (div_le_iff₀ (mul_pos ha1 hs0)).mpr
          have hid : 2 / (a+1) * (s-a+1) * ((a+1)*s) = 2 * (s-a+1) * s := by
            field_simp [ha1.ne']
          rw [hid]; nlinarith [sq_nonneg (s-a)]
    have hb : max (2 - (2 * a^2 / (a+1)) / s) 0 ≤ 2 / (a+1) * Real.exp (s-a) :=
      max_le (halg.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) scale))
        (mul_nonneg scale (Real.exp_pos _).le)
    calc
      _ ≤ Real.exp (1 - s) * (2 / (a+1) * Real.exp (s-a)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add, show 1-s+(s-a) = 1-a by ring]
  · have hb := candidate_le_treePrice (t := 2 * a^2 / (a+1)) ha
    have hid : 2 - (2 * a^2 / (a+1)) / a = 2 / (a+1) := by
      field_simp [ha1.ne', ha0.ne']
      ring
    unfold candidate at hb
    rw [hid, max_eq_left scale, mul_comm] at hb
    exact hb

/-- Every tail length occurs in the parametrization. -/
theorem treePrice_tail_covers {t : ℝ} (ht : 1 ≤ t) :
    ∃ a : ℝ, 1 ≤ a ∧ 2 * a^2 / (a+1) = t := by
  have ht0 : 0 ≤ t := by linarith
  have hd : 0 ≤ t^2 + 8*t := by positivity
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg (t^2 + 8*t)
  have hs3 : 3 ≤ Real.sqrt (t^2 + 8*t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+1 by linarith)]
  let a := (t + Real.sqrt (t^2 + 8*t)) / 4
  have ha : 1 ≤ a := by dsimp [a]; linarith
  refine ⟨a, ha, (div_eq_iff (show a+1 ≠ 0 by linarith)).mpr ?_⟩
  dsimp [a]; nlinarith

/-- A single continued-fraction step in the numerical estimate. -/
noncomputable def momentStep (j x : ℝ) : ℝ := (1 + j*x) / (2+j+2*j*x)

/-- Derive the ratio recurrence from the two moment identities in the paper.
`A, B` denote the previous moments; `U, V` are the current moments. -/
theorem momentRatio {j A B U V : ℝ} (hj : 0 < j) (hU : 0 < U)
    (hV : 0 ≤ V) (hshift : A = U + 2*B) (hparts : U = j*(B-V)) :
    B / A = momentStep j (V/U) := by
  have hB : 0 < B := by
    by_contra! hb
    have h' := mul_nonpos_of_nonneg_of_nonpos hj.le (show B - V ≤ 0 by linarith)
    linarith
  have hA : 0 < A := by linarith
  have hD : 0 < 2+j+2*j*(V/U) := by positivity
  unfold momentStep
  apply (div_eq_div_iff hA.ne' hD.ne').mpr
  field_simp [hU.ne']
  rw [hshift]
  nlinarith [congrArg (fun q : ℝ => U * q) hparts]

theorem momentStep_strict {j x y : ℝ} (hj : 0 < j) (hx : 0 ≤ x) (hxy : x < y) :
    momentStep j x < momentStep j y := by
  have hy := hx.trans hxy.le
  unfold momentStep
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_pos (sq_pos_of_pos hj) (sub_pos.mpr hxy)]

/-- From the moment identities and the terminal half bound, five strict
rational steps enclose the integral by the fraction in Theorem 1.4. -/
theorem fiveMomentBound (u : ℕ → ℝ) (hu : ∀ i ≤ 5, 0 ≤ u i)
    (hrec : ∀ j : ℕ, j < 5 → u j = momentStep (j+1 : ℕ) (u (j+1)))
    (h5 : u 5 < 1/2) :
    u 0 < 1087/3008 ∧ 2+2*u 0 < 4095/1504 ∧ (4095/1504 : ℝ) < (16501/10000)^2 := by
  have step (j : ℕ) (hj : j < 5) (q : ℝ) (hq : u (j+1) < q) :
      u j < momentStep (j+1 : ℕ) q := by
    rw [hrec j hj]
    apply momentStep_strict _ (hu _ (by omega)) hq
    exact_mod_cast Nat.zero_lt_succ j
  have h4 := step 4 (by decide) _ h5
  norm_num [momentStep] at h4
  have h3 := step 3 (by decide) _ h4
  norm_num [momentStep] at h3
  have h2 := step 2 (by decide) _ h3
  norm_num [momentStep] at h2
  have h1 := step 1 (by decide) _ h2
  norm_num [momentStep] at h1
  have h0 := step 0 (by decide) _ h1
  norm_num [momentStep] at h0
  exact ⟨h0, by linarith, by norm_num⟩


/-! An independent differential certificate for the improper integral in
Theorem 1.4. The degree-six rational function is positive on the positive
axis. Its negative derivative dominates the integrand with an explicit
nonnegative remainder. This gives the strict decimal comparison even
without invoking the five moment identities. -/

open Polynomial

private noncomputable def numPoly : Polynomial ℝ :=
  756032 + 1977984*X + 2081264*X^2 + 1103248*X^3 + 295848*X^4 + 32512*X^5 + 90*X^6

private noncomputable def tailMajorant (x : ℝ) : ℝ :=
  Real.exp (-x) * (numPoly.eval x / (32692 * (x+2)^6))

private theorem tailMajorant_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tailMajorant x := by
  unfold tailMajorant
  apply mul_nonneg (Real.exp_pos _).le
  apply div_nonneg _ (by positivity)
  simp [numPoly]
  positivity

private theorem tailMajorant_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt tailMajorant
      (-(Real.exp (-x) / (x+2)) - 45/16346 * Real.exp (-x) * (x/(x+2))^7) x := by
  have h : x+2 ≠ 0 := by linarith
  have hd := ((((hasDerivAt_id' x).add_const 2).fun_pow 6).const_mul 32692)
  have hq := (numPoly.hasDerivAt x).fun_div hd
    (show 32692 * (x+2)^6 ≠ 0 by positivity)
  have hg := (hasDerivAt_id' x).neg.exp.fun_mul hq
  convert hg using 1
  · rfl
  · simp [numPoly, Polynomial.derivative_mul]
    field_simp [h]
    ring

/-- Uniform enclosure of every truncation, defining the integral by any
antiderivative of the explicit integrand normalized to vanish at zero. -/
theorem truncatedIntegralBound (F : ℝ → ℝ) (h0 : F 0 = 0)
    (hF : ∀ x : ℝ, 0 ≤ x → HasDerivAt F (Real.exp (-x)/(x+2)) x)
    {b : ℝ} (hb : 0 ≤ b) : F b ≤ 11813/32692 := by
  let G := fun x => F x + tailMajorant x
  let d := fun x : ℝ => -(45/16346 * Real.exp (-x) * (x/(x+2))^7)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G (d x) x := by
    convert (hF x hx).add (tailMajorant_deriv hx) using 1
    dsimp [d]; ring
  have hmono : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ici 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      dsimp [d]
      apply neg_nonpos.mpr
      positivity
  have hc := hmono (show (0:ℝ) ∈ Set.Ici 0 by exact le_rfl)
    (show b ∈ Set.Ici 0 from hb) hb
  change F b + tailMajorant b ≤ F 0 + tailMajorant 0 at hc
  have hzero : tailMajorant 0 = 11813/32692 := by norm_num [tailMajorant, numPoly]
  rw [h0, hzero, zero_add] at hc
  linarith [tailMajorant_nonneg hb]

/-- A limit of the truncations satisfies the strict rational and decimal bounds
of section 5. Change of variables from the paper's integral gives
`I = 2 + 2 * a`. -/
theorem improperIntegralBound (F : ℝ → ℝ) (h0 : F 0 = 0)
    (hF : ∀ x : ℝ, 0 ≤ x → HasDerivAt F (Real.exp (-x)/(x+2)) x)
    {a : ℝ} (ha : Filter.Tendsto F Filter.atTop (nhds a)) :
    a < 1087/3008 ∧ 2+2*a < 4095/1504 ∧ 2+2*a < (16501/10000)^2 := by
  have bound : a ≤ 11813/32692 := le_of_tendsto ha <|
    (Filter.eventually_ge_atTop (0 : ℝ)).mono (fun _ hx => truncatedIntegralBound F h0 hF hx)
  constructor
  · linarith
  constructor <;> nlinarith


end DistinctCycleLengths.TreeBound
