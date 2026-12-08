module
public import Std

/-! Arithmetic for the two rank-four pieces in Appendix C. The cut counts,
rank identities and certified reserves are inputs supplied by the graph proof.
The list below enumerates gap lengths, without encoding graphs or weights. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoGapRank

inductive CorePair where
  | bicliqueWheel
  | twoBicliques
  deriving DecidableEq

def rankCap : CorePair → Nat
  | .bicliqueWheel => 21
  | .twoBicliques => 29

/-- Common denominator of the budget, the slope, and the two reserve floors
from the rank-four rows of `B8495_rigid_weak_R9_atom_inputs.json`. -/
def scale : Nat := 1557000000000000

theorem scaled_constants :
    569343000000000 * 6000 = scale * (2 * 1097) ∧
    671500000000 * 3114000 = scale * 1343 ∧
    181225200000000 * 1297500 = scale * 151021 ∧
    184627830918213 * 10^12 = scale * 118579210609 ∧
    189477932867991 * 10^12 = scale * 121694240763 := by decide

/-- The two-cubic budget and the sum of the two certified reserve floors
do not cover the rim debt at child rank `r-1`. All terms have been
multiplied by `scale`. -/
def debtUncovered (c : CorePair) (r : Nat) : Prop :=
  181225200000000 + 671500000000 * (r-1) + 184627830918213 +
    (match c with
      | .bicliqueWheel => 189477932867991
      | .twoBicliques => 184627830918213) < 569343000000000

theorem debtUncovered_iff (c : CorePair) (r : Nat) :
    debtUncovered c r ↔ r ≤ rankCap c := by
  cases c <;> simp only [debtUncovered, rankCap] <;> omega

/-- Eliminate the number `p` of parallel nodes in the two SPQR counts. -/
theorem rank_eq {r p h k t : Nat} (hr : r-1 = 7+p)
    (hports : h+k+t = p+2) : r = 6+h+k+t := by omega

/-- When the two cores have disjoint nonhub vertex sets, their incident
terminal spokes are counted separately. A three-edge cut is forbidden on
each shore. This infers the necessary two distinct spokes from those inputs. -/
theorem two_spokes_of_cut_counts {l s t : Nat} (ht : t = l+s)
    (hl : 3+l ≠ 3) (hs : 3+s ≠ 3) : 2 ≤ t := by omega

/-- Predicate used to enumerate the oriented lengths `(h,k)`. The common
lower bound follows from parent rank at least 17 and at most four terminal
spokes. The double-biclique case only uses the cut when both gaps are positive. -/
def inWindow (c : CorePair) (h k : Nat) : Bool :=
  match c with
  | .bicliqueWheel => decide (h ≤ k ∧ 7 ≤ h+k ∧ h+k ≤ 15)
  | .twoBicliques => decide (h ≤ k ∧ 7 ≤ h+k ∧ ((h=0 ∧ k ≤ 23) ∨ (0<h ∧ h+k ≤ 21)))

/-- Try the finite ranges used in the checker, including the three extra
lengths in the double-biclique zero-gap case. -/
def checkedPairs (c : CorePair) : List (Nat × Nat) :=
  ((List.range 11).flatMap (fun h => (List.range 24).map (fun k => (h,k)))).filter
    (fun hk => inWindow c hk.1 hk.2)

theorem mem_checkedPairs_iff (c : CorePair) (h k : Nat) :
    (h,k) ∈ checkedPairs c ↔ inWindow c h k = true := by
  simp only [checkedPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_range, Prod.mk.injEq]
  constructor
  · exact fun x => x.2
  · intro hw
    refine ⟨⟨h, ?_, k, ?_, rfl, rfl⟩, hw⟩
    all_goals cases c <;> simp only [inWindow, decide_eq_true_eq] at hw <;> omega

/-- Given the preceding graph-theoretic counts, every remaining parameter
pair occurs in the finite list. This also covers two identified terminals. -/
theorem mem_checked_pairs {c : CorePair} {r p h k t : Nat}
    (hr : r-1 = 7+p) (hports : h+k+t = p+2) (hlo : 17 ≤ r)
    (hdebt : debtUncovered c r) (horder : h ≤ k) (hfour : t ≤ 4)
    (hcut : c = .twoBicliques → 0 < h → 2 ≤ t) :
    (h,k) ∈ checkedPairs c := by
  have hrank := rank_eq hr hports
  have hcap := (debtUncovered_iff c r).mp hdebt
  apply (mem_checkedPairs_iff c h k).mpr
  cases c with
  | bicliqueWheel =>
    simp only [inWindow, decide_eq_true_eq]
    simp only [rankCap] at hcap
    omega
  | twoBicliques =>
    specialize hcut rfl
    simp only [inWindow, decide_eq_true_eq]
    simp only [rankCap] at hcap
    omega

/-- For every positive-gap chart the Python checker only needs its
`1..10` by `1..20` loops. The extended `21..23` loop is exclusively a
double-biclique zero gap. -/
theorem checker_loop_coverage {c : CorePair} {h k : Nat}
    (hm : (h,k) ∈ checkedPairs c) :
    (h=0 ∧ 1 ≤ k ∧ k ≤ 20) ∨
    (1 ≤ h ∧ h ≤ 10 ∧ h ≤ k ∧ k ≤ 20) ∨
    (c = .twoBicliques ∧ h=0 ∧ 21 ≤ k ∧ k ≤ 23) := by
  have hw := (mem_checkedPairs_iff c h k).mp hm
  cases c <;> simp only [inWindow, decide_eq_true_eq] at hw <;> simp <;> omega

/-- Counts of oriented pairs of gap lengths before graph construction,
terminal-spoke selection and the primality test. -/
theorem checked_pair_counts :
    (checkedPairs .bicliqueWheel).length = 56 ∧
    (checkedPairs .twoBicliques).length = 118 := by decide +kernel

end DistinctCycleLengths.V2.TwoGapRank
