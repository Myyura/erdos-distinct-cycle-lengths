module

public import DistinctCycleLengths.TreeCounts
public import DistinctCycleLengths.TreeSeed

/-! # Uniform spanning trees and the transfer-current input

The explicit input is the coefficient identity for the probability generating
function of the number of occupied cycle edges, expanded at one. Every other
count and marginal in the reduction uses the actual uniform law on the finite
set of spanning trees. -/

@[expose] public section
namespace DistinctCycleLengths.SpanningTree

open SimpleGraph Finset TreeBound
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n))

def missingProbability (e : Edge n) : ℝ :=
  if e ∈ G.edgeFinset then (absentCount G e : ℝ)/(trees G).card else 0

def fundamentalProbability (c : Finset (Edge n)) : ℝ :=
  (fundamentalCount G c : ℝ)/(trees G).card

private theorem count_pos (hG : G.Connected) : 0 < ((trees G).card : ℝ) := by
  exact_mod_cast (trees_nonempty G hG).card_pos

private theorem cycleSubset {c} (hc : c ∈ cycleSets G) : c ⊆ G.edgeFinset :=
  mem_powerset.mp (mem_filter.mp hc).1

private theorem totalMissing (c : Finset (Edge n)) (hc : c ∈ cycleSets G) :
    (∑ e ∈ c, missingProbability G e) * ((trees G).card : ℝ) =
      ↑(∑ e ∈ c, absentCount G e) := by
  rw [Finset.sum_mul, Nat.cast_sum]
  apply sum_congr rfl; intro e he
  rw [missingProbability, ite_eq_left (cycleSubset G hc he)]
  by_cases h : (trees G).card = 0
  · have hz : trees G = ∅ := card_eq_zero.mp h
    simp [absentCount, hz]
  · exact div_mul_cancel₀ _ (by exact_mod_cast h)

theorem missing_positive (hG : G.Connected) {c} (hc : c ∈ cycleSets G)
    {e} (he : e ∈ c) : 0 < missingProbability G e := by
  simp only [missingProbability, ite_eq_left (cycleSubset G hc he)]
  exact div_pos (by exact_mod_cast absentCount_pos_of_cycle G hG hc he) (count_pos G hG)

theorem cycle_total_at_least_one (hG : G.Connected) {c} (hc : c ∈ cycleSets G) :
    1 ≤ ∑ e ∈ c, missingProbability G e := by
  apply (le_of_mul_le_mul_right _ (count_pos G hG))
  rw [one_mul, totalMissing G c hc]
  exact_mod_cast cycle_missing_total G hc

theorem probability_rank_sum (hG : G.Connected) :
    (∑ c ∈ cycleSets G, fundamentalProbability G c) = rank G := by
  unfold fundamentalProbability
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, sum_fundamentalCount, Nat.cast_mul]
  field_simp [(count_pos G hG).ne']

theorem cycle_marginal (hG : G.Connected) (e : Edge n) (a : ℝ) (ha : 0 < a) :
    (∑ c ∈ cycleSets G, if e ∈ c then fundamentalProbability G c *
      (if e ∈ G.edgeFinset then a else 0) / (c.card * a) else 0) = missingProbability G e := by
  by_cases he : e ∈ G.edgeFinset
  · rw [missingProbability, ite_eq_left he, absentCount_eq G e he, Nat.cast_sum]
    simp only [ite_eq_left he, div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl; intro c hc
    rw [witnessCount_eq G hc]
    by_cases hec : e ∈ c
    · simp only [ite_eq_left hec, fundamentalProbability, fundamentalCount_eq G hc, Nat.cast_mul]
      have hk : 0 < (c.card : ℝ) := by exact_mod_cast (cycle_nonempty G hc).card_pos
      field_simp [(count_pos G hG).ne', ha.ne', hk.ne']
    · simp [hec]
  · simp [missingProbability, he]

/-- Coefficients of
`E [(1+z)^|T∩c|] = ∏ᵢ (1+λᵢz)`
for the uniform spanning tree on each connected simple graph. Here
`λᵢ` are the eigenvalues of the transfer-current operator restricted
to the cycle, padded to exactly `|c|-1` entries. -/
def CycleTransferLaw : Prop :=
  ∀ {v : ℕ} (H : SimpleGraph (Fin v)), H.Connected → ∀ c ∈ cycleSets H,
    ∃ w : Fin (c.card-1) → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      ∀ j : ℕ, ((∑ T ∈ trees H, (c ∩ T).card.choose j : ℕ) : ℝ) =
        (trees H).card * ∑ S ∈ (univ : Finset (Fin (c.card-1))).powersetCard j, ∏ i ∈ S, w i

theorem fundamental_exp_of_transfer (hLaw : CycleTransferLaw) (hG : G.Connected)
    {c} (hc : c ∈ cycleSets G) :
    fundamentalProbability G c ≤ Real.exp (1 - ∑ e ∈ c, missingProbability G e) := by
  obtain ⟨w,hw,hcoeff⟩ := hLaw G hG c hc
  have hN := count_pos G hG
  have hk := (cycle_nonempty G hc).card_pos
  have hcard : (univ : Finset (Fin (c.card-1))).card = c.card-1 := by simp
  have ht := hcoeff (c.card-1)
  have hpow : (univ : Finset (Fin (c.card-1))).powersetCard (c.card-1) = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin (c.card-1)))
  rw [count_cycle_top G hc, hpow, sum_singleton] at ht
  have hp : fundamentalProbability G c = ∏ i, w i := by
    unfold fundamentalProbability
    apply (div_eq_iff hN.ne').mpr; simpa [mul_comm] using ht
  rw [hp]
  apply spectralProduct univ w (fun i _ => (hw i).1)
  have h1 := hcoeff 1
  simp only [Nat.choose_one_right, powersetCard_one, sum_map, Function.Embedding.coeFn_mk,
    prod_singleton] at h1
  have hocc := congrArg (fun z : ℕ => (z : ℝ)) (count_cycle_occupancy G c)
  push_cast only [Nat.cast_add,Nat.cast_mul] at hocc
  rw [← totalMissing G c hc, h1] at hocc
  rw [hcard, Nat.cast_sub (by omega : 1 ≤ c.card), Nat.cast_one]
  apply (mul_right_cancel₀ hN.ne')
  nlinarith

theorem connected_uniform_tree_price (hLaw : CycleTransferLaw) {v : ℕ}
    (H : SimpleGraph (Fin v)) (hH : H.Connected) (a : ℝ) (ha : 0 < a) :
    2 * (rank H : ℝ) - (edgeCount H : ℝ) * a ≤
      ∑ c ∈ cycleSets H, treePrice (c.card * a) := by
  let C := ↥(cycleSets H)
  let ed := fun c : C => c.val
  let x := fun e : Edge v => if e ∈ H.edgeFinset then a else 0
  let p := fun c : C => fundamentalProbability H c.val
  let len := fun c : C => (c.val.card : ℝ)*a
  let rho := missingProbability H
  let s := fun c : C => ∑ e ∈ c.val, rho e
  have lenEq (c : C) : len c = ∑ e ∈ ed c, x e := by
    have he (e) (h : e ∈ c.val) : x e = a := ite_eq_left (cycleSubset H c.property h)
    calc
      _ = ∑ _e ∈ c.val, a := by simp [len]
      _ = _ := sum_congr rfl (fun e h => (he e h).symm)
  have hp (c : C) : 0 ≤ p c := by dsimp [p,fundamentalProbability]; positivity
  have lenpos (c : C) : 0 < len c :=
    mul_pos (by exact_mod_cast (cycle_nonempty H c.property).card_pos) ha
  have cost := weightedTreeCost ed x rho p len lenEq
    (fun e => by dsimp [x]; split_ifs <;> linarith) lenpos hp
    (fun c _ h => missing_positive H hH c.property h)
    (fun e => by
      let f := fun c : Finset (Edge v) => if e ∈ c then fundamentalProbability H c * x e / (c.card*a) else 0
      exact (sum_coe_sort (cycleSets H) f).trans (cycle_marginal H hH e a ha))
  have total : ∑ e, x e = (edgeCount H : ℝ)*a := by
    unfold x; rw [Finset.sum_ite_mem, univ_inter]; simp [edgeCount]
  rw [total] at cost
  have hsum : ∑ c : C, p c = rank H := by
    exact (sum_coe_sort (cycleSets H) (fundamentalProbability H)).trans (probability_rank_sum H hH)
  have hprice := priceFromMarginals p len s hsum cost hp
    (fun c => cycle_total_at_least_one H hH c.property)
    (fun c => fundamental_exp_of_transfer H hLaw hH c.property)
  exact hprice.trans_eq (sum_coe_sort (cycleSets H) (fun c => treePrice (c.card*a)))

theorem uniformTreePrice_of_transfer (hLaw : CycleTransferLaw) : UniformTreePrice :=
  fun H hH _ a ha => connected_uniform_tree_price hLaw H hH a ha

theorem sharpCoefficient_le_of_transfer (hLaw : CycleTransferLaw) :
    sharpCoefficient ≤ Real.sqrt treeIntegralConstant :=
  sharpCoefficient_le_of_uniformTreePrice (uniformTreePrice_of_transfer hLaw)

end
end DistinctCycleLengths.SpanningTree
