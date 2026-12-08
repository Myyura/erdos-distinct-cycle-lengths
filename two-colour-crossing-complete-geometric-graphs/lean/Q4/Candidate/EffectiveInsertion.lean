import Q4.Candidate.ProgramPlacement
import Mathlib.Data.List.FinRange

/-! Deterministic finite search for the common-radius insertion.  The counter
records predicate calls made by the recursive search, rather than an unrelated
declared running-time budget.  Arithmetic bit costs are treated separately. -/
namespace Q4.Candidate.EffectiveInsertion
open Q4.Candidate.ConvexSeparation Q4.Candidate.UniformInsertion
open Q4.Candidate.OrientationPreservation

def scan {α : Type*} (test : α → Bool) : List α → Option α × ℕ
  | [] => (none, 0)
  | x :: xs => if test x then (some x, 1)
      else let result := scan test xs; (result.1, result.2 + 1)

theorem scan_calls_le {α : Type*} (test : α → Bool) (xs : List α) :
    (scan test xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    cases h : test x
    · simpa [scan, h] using Nat.add_le_add_right ih 1
    · simp [scan, h]

theorem scan_sound {α : Type*} (test : α → Bool) (xs : List α) (x : α)
    (h : (scan test xs).1 = some x) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp [scan] at h
  | cons y ys ih =>
    cases hy : test y
    · have hh : (scan test ys).1 = some x := by simpa [scan, hy] using h
      exact ⟨List.mem_cons_of_mem y (ih hh).1, (ih hh).2⟩
    · have hx : y = x := by simpa [scan, hy] using h
      subst y
      exact ⟨by simp, hy⟩

theorem scan_none_iff {α : Type*} (test : α → Bool) (xs : List α) :
    (scan test xs).1 = none ↔ ∀ x ∈ xs, test x = false := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih => cases h : test x <;> simp [scan, h, ih]

theorem scan_complete {α : Type*} (test : α → Bool) (xs : List α)
    (h : ∃ x ∈ xs, test x = true) : ∃ x, (scan test xs).1 = some x := by
  cases he : (scan test xs).1 with
  | none =>
    obtain ⟨x, hx, ht⟩ := h
    have hf := (scan_none_iff test xs).mp he x hx
    simp [ht] at hf
  | some x => exact ⟨x, rfl⟩

def admissible (old : Finset Point) (p : Point) : Bool :=
  decide (p ∉ old ∧ ∀ a ∈ old, ∀ b ∈ old, a ≠ b → orient a b p ≠ 0)

theorem admissible_iff (old : Finset Point) (p : Point) :
    admissible old p = true ↔
      p ∉ old ∧ ∀ a ∈ old, ∀ b ∈ old, a ≠ b → orient a b p ≠ 0 := by
  simp [admissible]

def candidates (M : ℕ) (r : Point) (delta : ℚ) : List Point :=
  (List.finRange (gridSide M)).flatMap fun i =>
    (List.finRange (gridSide M)).map fun j => insertionPoint r delta (i, j)

theorem mem_candidates (M : ℕ) (r p : Point) (delta : ℚ) :
    p ∈ candidates M r delta ↔
      ∃ ij : Fin (gridSide M) × Fin (gridSide M), p = insertionPoint r delta ij := by
  simp only [candidates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨i, j, hj⟩
    exact ⟨(i,j), hj.symm⟩
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨i,j,rfl⟩

theorem candidates_length (M : ℕ) (r : Point) (delta : ℚ) :
    (candidates M r delta).length = (gridSide M)^2 := by
  simp [candidates, List.length_flatMap, pow_two]

def choosePoint (M : ℕ) (old : Finset Point) (r : Point) (delta : ℚ) :
    Option Point × ℕ := scan (admissible old) (candidates M r delta)

theorem choosePoint_sound (M : ℕ) (old : Finset Point) (r p : Point) (delta : ℚ)
    (h : (choosePoint M old r delta).1 = some p) :
    (∃ ij : Fin (gridSide M) × Fin (gridSide M), p = insertionPoint r delta ij) ∧
      p ∉ old ∧ ∀ a ∈ old, ∀ b ∈ old, a ≠ b → orient a b p ≠ 0 := by
  have hh := scan_sound (admissible old) (candidates M r delta) p h
  exact ⟨(mem_candidates M r p delta).mp hh.1, (admissible_iff old p).mp hh.2⟩

theorem choosePoint_calls_le (M : ℕ) (old : Finset Point) (r : Point) (delta : ℚ) :
    (choosePoint M old r delta).2 ≤ (gridSide M)^2 := by
  simpa [choosePoint, candidates_length] using
    scan_calls_le (admissible old) (candidates M r delta)

theorem choosePoint_complete (M : ℕ) (old : Finset Point) (hsize : old.card ≤ M)
    (hgp : GeneralPosition old) (r : Point) (eta delta : ℚ)
    (heta : 0 < eta) (hr : phi r ≤ -eta) (hd : 0 < delta)
    (hq : delta ≤ 1/4) (hm : delta ≤ eta/8)
    (hheight : |r.2| + delta/2 ≤ 2) :
    ∃ p, (choosePoint M old r delta).1 = some p := by
  obtain ⟨ij, hp, hgen, _⟩ :=
    fixed_grid_extension M old hsize hgp r eta delta heta hr hd hq hm hheight
  apply scan_complete
  refine ⟨insertionPoint r delta ij, (mem_candidates M r _ delta).mpr ⟨ij,rfl⟩, ?_⟩
  apply (admissible_iff old _).mpr
  refine ⟨hp, ?_⟩
  intro a ha b hb hab
  exact hgen a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    _ (Finset.mem_insert_self _ _) hab (by intro h; exact hp (h ▸ ha))
      (by intro h; exact hp (h ▸ hb))

theorem grid_candidate_valid (M : ℕ) (r : Point) (eta delta : ℚ)
    (heta : 0 < eta) (hr : phi r ≤ -eta) (hd : 0 < delta)
    (hq : delta ≤ 1/4) (hm : delta ≤ eta/8)
    (hheight : |r.2| + delta/2 ≤ 2)
    (ij : Fin (gridSide M) × Fin (gridSide M)) :
    (Vertex.program (insertionPoint r delta ij)).valid := by
  let p := insertionPoint r delta ij
  have hbox := insertion_in_box r delta hd ij
  have hry : |r.2| ≤ 2 := by linarith
  have hpert := perturbation_inside r eta delta (p.1-r.1) (p.2-r.2)
    heta hr hry hd.le hq hm (by dsimp [p]; linarith [hbox.1])
      (by dsimp [p]; linarith [hbox.2])
  have he : perturb r (p.1-r.1) (p.2-r.2) = p := by
    apply Prod.ext <;> dsimp [perturb] <;> ring
  rw [he] at hpert
  have habs : |p.2| ≤ |p.2-r.2| + |r.2| := by
    simpa using abs_add_le (p.2-r.2) r.2
  have hy : |p.2| ≤ 2 := by dsimp [p] at *; linarith [hbox.2]
  exact ⟨hpert, abs_le.mp hy⟩

def batch (M : ℕ) (delta : ℚ) (old : Finset Point) : List Point → Option (List Point) × ℕ
  | [] => (some [], 0)
  | r :: rs =>
    let chosen := choosePoint M old r delta
    match chosen.1 with
    | none => (none, chosen.2)
    | some p =>
      let rest := batch M delta (insert p old) rs
      (rest.1.map (p :: ·), chosen.2 + rest.2)

theorem batch_calls_le (M : ℕ) (delta : ℚ) (old : Finset Point) (rs : List Point) :
    (batch M delta old rs).2 ≤ rs.length * (gridSide M)^2 := by
  induction rs generalizing old with
  | nil => simp [batch]
  | cons r rs ih =>
    have hc := choosePoint_calls_le M old r delta
    cases he : (choosePoint M old r delta).1 with
    | none =>
      simp only [batch, he, List.length_cons]
      nlinarith
    | some p =>
      have hi := ih (insert p old)
      simp only [batch, he, Option.map, List.length_cons]
      nlinarith

theorem batch_correct (M : ℕ) (old : Finset Point) (rs : List Point)
    (hsize : old.card + rs.length ≤ M) (hgp : GeneralPosition old)
    (eta delta : ℚ) (heta : 0 < eta) (hd : 0 < delta)
    (hq : delta ≤ 1/4) (hm : delta ≤ eta/8)
    (hproto : ∀ r ∈ rs, phi r ≤ -eta ∧ |r.2| + delta/2 ≤ 2) :
    ∃ ps, (batch M delta old rs).1 = some ps ∧
      ps.length = rs.length ∧ ps.Nodup ∧ (∀ p ∈ ps, p ∉ old) ∧
      GeneralPosition (old ∪ ps.toFinset) ∧ List.Forall₂ (Placed M delta) rs ps := by
  induction rs generalizing old with
  | nil => exact ⟨[], by simp [batch], rfl, List.nodup_nil, by simp, by simpa using hgp,
      List.Forall₂.nil⟩
  | cons r rs ih =>
    have hr := hproto r (by simp)
    obtain ⟨p, hp⟩ := choosePoint_complete M old (by simpa using (show old.card ≤ M by
      simp only [List.length_cons] at hsize; omega)) hgp r eta delta heta hr.1 hd hq hm hr.2
    have hs := choosePoint_sound M old r p delta hp
    have hgp' := generalPosition_insert old p hgp hs.2.2
    have hsize' : (insert p old).card + rs.length ≤ M := by
      rw [Finset.card_insert_of_notMem hs.2.1]
      simp only [List.length_cons] at hsize
      omega
    obtain ⟨ps, hrun, hlen, hnd, hout, hgen, hplaced⟩ := ih (insert p old) hsize' hgp'
      (fun q hq => hproto q (by simp [hq]))
    have hpnot : p ∉ ps := by
      intro hh
      exact hout p hh (by simp)
    refine ⟨p :: ps, ?_, by simp [hlen], List.nodup_cons.mpr ⟨hpnot,hnd⟩, ?_, ?_, ?_⟩
    · simp [batch, hp, hrun]
    · intro q hq hqold
      rcases List.mem_cons.mp hq with rfl | hqtail
      · exact hs.2.1 hqold
      · exact hout q hqtail (Finset.mem_insert_of_mem hqold)
    · simpa [List.toFinset_cons, Finset.union_insert] using hgen
    · obtain ⟨ij, hij⟩ := hs.1
      have hv : (Vertex.program p).valid := by
        rw [hij]
        exact grid_candidate_valid M r eta delta heta hr.1 hd hq hm hr.2 ij
      exact List.Forall₂.cons ⟨ij,hij,hv⟩ hplaced

theorem common_radius_batch (M : ℕ) (base : Finset Point) (rs : List Point)
    (hsize : base.card + rs.length ≤ M) (hgp : GeneralPosition base)
    (hproto : ∀ r ∈ rs, phi r < 0 ∧ |r.2| < 2) :
    let delta := constructionRadius base rs.toFinset
    ∃ ps, (batch M delta base rs).1 = some ps ∧
      ps.length = rs.length ∧ ps.Nodup ∧ (∀ p ∈ ps, p ∉ base) ∧
      GeneralPosition (base ∪ ps.toFinset) ∧ List.Forall₂ (Placed M delta) rs ps ∧
      (batch M delta base rs).2 ≤ M * (gridSide M)^2 := by
  dsimp only
  let R := rs.toFinset
  let delta := constructionRadius base R
  have hpr : ∀ r ∈ R, phi r < 0 ∧ |r.2| < 2 := by
    intro r hr
    exact hproto r (List.mem_toFinset.mp hr)
  have hd : 0 < delta := constructionRadius_positive base R hpr
  have hc : 0 < capMargin R := finiteMargin_positive R _ (by
    intro r hr; exact neg_pos.mpr (hpr r hr).1)
  have hb := constructionRadius_bounds base R
  have hmargin : ∀ r ∈ rs, phi r ≤ -capMargin R ∧ |r.2| + delta/2 ≤ 2 := by
    intro r hr
    have hrR : r ∈ R := List.mem_toFinset.mpr hr
    have hcap := finiteMargin_le R (fun r => -phi r) r hrR
    have hheight := finiteMargin_le R (fun r => 2-|r.2|) r hrR
    change capMargin R ≤ -phi r at hcap
    change heightMargin R ≤ 2-|r.2| at hheight
    dsimp [delta]
    constructor <;> linarith [hb.2.2.1]
  obtain ⟨ps, hrun, hlen, hnd, hout, hgen, hplaced⟩ :=
    batch_correct M base rs hsize hgp (capMargin R) delta hc hd hb.1 hb.2.1 hmargin
  refine ⟨ps, hrun, hlen, hnd, hout, hgen, hplaced, ?_⟩
  exact (batch_calls_le M delta base rs).trans
    (Nat.mul_le_mul_right _ (by omega : rs.length ≤ M))

/-- At most a quadratic number of old-point tests is needed for each candidate.
This is the resulting degree-seven test budget, before arithmetic bit costs. -/
theorem insertion_test_budget (M : ℕ) :
    M * (gridSide M)^2 * (M^2 + M + 1) ≤ 48 * (M+1)^7 := by
  have hside : gridSide M ≤ 4*(M+1)^2 := by unfold gridSide; nlinarith
  have htests : M^2+M+1 ≤ 3*(M+1)^2 := by nlinarith
  have hsquare : (gridSide M)^2 ≤ (4*(M+1)^2)^2 :=
    Nat.pow_le_pow_left hside 2
  calc
    M*(gridSide M)^2*(M^2+M+1)
        ≤ (M+1)*(4*(M+1)^2)^2*(3*(M+1)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsquare) htests
    _ = 48*(M+1)^7 := by ring

end Q4.Candidate.EffectiveInsertion

#print axioms Q4.Candidate.EffectiveInsertion.scan_sound
#print axioms Q4.Candidate.EffectiveInsertion.scan_complete
#print axioms Q4.Candidate.EffectiveInsertion.choosePoint_sound
#print axioms Q4.Candidate.EffectiveInsertion.choosePoint_complete
#print axioms Q4.Candidate.EffectiveInsertion.choosePoint_calls_le
#print axioms Q4.Candidate.EffectiveInsertion.grid_candidate_valid
#print axioms Q4.Candidate.EffectiveInsertion.batch_calls_le
#print axioms Q4.Candidate.EffectiveInsertion.batch_correct
#print axioms Q4.Candidate.EffectiveInsertion.common_radius_batch
#print axioms Q4.Candidate.EffectiveInsertion.insertion_test_budget
