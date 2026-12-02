module
public import DistinctCycleLengths.RankThreshold
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Corollary 6.2, bounded additive error. A bound at a rank is expressed
with an actual witness, allowing the reverse direction to choose its rank
*after* the vertex order has been fixed. -/
@[expose] public section
namespace DistinctCycleLengths
open SimpleGraph Finset
open scoped Classical

theorem coefficient_pos : 0 < sharpCoefficient := by
  let G : SimpleGraph (Fin 3) := ⊤
  have card : G.edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; decide
  have he : edgeCount G = 3 := by
    simpa only [edgeCount,edgeFinset_card, ← Nat.card_eq_fintype_card] using card
  have span {v : Fin 3} (p : G.Walk v v) (hp : p.IsCycle) : p.edges.toFinset = G.edgeFinset := by
    apply eq_of_subset_of_card_le
    · exact fun _ h => mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp h))
    · rw [card,List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges]
      exact hp.three_le_length
  have hd : DistinctLengths G := by
    intro a b p q hp hq _
    rw [← Walk.coe_edges_toFinset, ← Walk.coe_edges_toFinset,span p hp, span q hq]
  have hseed := rank_le_coefficient (G := G) connected_top hd (by omega)
  have hr : rank G = 1 := by simp [rank,he]
  rw [hr,he] at hseed
  by_contra! bad
  have := mul_nonpos_of_nonpos_of_nonneg bad (Real.sqrt_nonneg (↑(3:ℕ)))
  norm_num at hseed this
  linarith

private theorem rank_count {n : ℕ} (hn : 0 < n) :
    (maxRank n : ℝ) = (extremalEdges n : ℝ) + 1 - n := by
  let := Fin.pos_iff_nonempty.mp hn
  obtain ⟨G, hd, he⟩ := extremal_attained n
  simpa [maxRank,rank,he] using rank_eq_of_connected (extremal_connected hd he)

def BoundedRankDeficit (C : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → C * Real.sqrt n - K ≤ maxRank n

def LinearWitnessCost (C : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, 0 < r → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected ∧ DistinctLengths G ∧ rank G = r ∧ (edgeCount G : ℝ) ≤ (r:ℝ)^2/C^2 + K*r

theorem linearCost_of_boundedDeficit {C : ℝ} (hc : 0 < C) (h : BoundedRankDeficit C) :
    LinearWitnessCost C := by
  obtain ⟨K,hK,lower⟩ := h
  let B := K+1
  have hb : 0 < B := by dsimp [B]; linarith
  refine ⟨1 + (2*B+B^2)/C^2,by positivity,?_⟩
  intro r hr
  let t : ℝ := ((r:ℝ)+B)/C
  let n : ℕ := ⌈t^2⌉₊
  have ht : 0 < t := by dsimp [t]; positivity
  have hlow : t^2 ≤ n := Nat.le_ceil _
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (sq_pos_of_pos ht) hlow
  have hn : 0 < n := by exact_mod_cast hn0
  have hs : t ≤ Real.sqrt n := by
    apply (sq_le_sq₀ ht.le (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hn0.le]
  have tc : t*C = r+B := div_mul_cancel₀ _ hc.ne'
  have hmax := lower n hn
  have hrmax : r ≤ maxRank n := by
    exact_mod_cast (show (r:ℝ) ≤ maxRank n by
      dsimp [B] at tc; nlinarith [mul_le_mul_of_nonneg_right hs hc.le])
  obtain ⟨G,hg,hd,hgr⟩ := (realizable_iff_le_maxRank hn).mpr hrmax
  refine ⟨n,G,hg,hd,hgr,?_⟩
  have size := rank_eq_of_connected hg
  rw [hgr] at size
  have hnup : (n:ℝ) < t^2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have e1 : (edgeCount G : ℝ) ≤ t^2+r := by linarith
  apply e1.trans
  have hdiv : (r:ℝ)^2/C^2 + (1+(2*B+B^2)/C^2)*r =
      ((r:ℝ)^2+(2*B+B^2)*r)/C^2 + r := by ring
  rw [hdiv]
  apply add_le_add_left
  dsimp [t]
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg C)
  nlinarith [mul_le_mul_of_nonneg_left rr (sq_nonneg B)]

theorem boundedDeficit_of_linearCost {C : ℝ} (hc : 0 < C) (h : LinearWitnessCost C) :
    BoundedRankDeficit C := by
  obtain ⟨K,hK,cost⟩ := h
  refine ⟨1+C^2*K,by positivity,?_⟩
  intro n hn
  let r := maxRank n + 1
  obtain ⟨a,G,hg,hd,rg,he⟩ := cost r (Nat.succ_pos _)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (maxRank n))
  have hA : a ∈ realizableOrders r := ⟨G,hg,hd,rg⟩
  have hnlt : n < a := by
    by_contra! ha
    have hle : leastOrder r ≤ n := (Nat.sInf_le hA).trans ha
    have bad := (rank_threshold ⟨a,hA⟩ hn).mpr hle
    dsimp [r] at bad
    omega
  have ha := rank_eq_of_connected hg
  rw [rg] at ha
  have costN : (n:ℝ) ≤ (r:ℝ)^2/C^2 + K*r := by
    have : (n:ℝ) < a := by exact_mod_cast hnlt
    linarith
  have bound := mul_le_mul_of_nonneg_right costN (sq_nonneg C)
  rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')] at bound
  have hr0 : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have non : 0 ≤ C^2*K := mul_nonneg (sq_nonneg C) hK
  have ub : C*Real.sqrt n ≤ (r:ℝ) + C^2*K := by
    apply (sq_le_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) (add_nonneg hr0 non)).mp
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [mul_nonneg non hr0,sq_nonneg (C^2*K)]
  simp only [r,Nat.cast_add,Nat.cast_one] at ub
  linarith

theorem bounded_deficit_iff_linear_witness_cost :
    BoundedRankDeficit sharpCoefficient ↔ LinearWitnessCost sharpCoefficient :=
  ⟨linearCost_of_boundedDeficit coefficient_pos,boundedDeficit_of_linearCost coefficient_pos⟩


/-- Big-O at every positive order, with an arbitrary constant absorbing the
finite prefix. -/
def BoundedEdgeError : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
    |(extremalEdges n : ℝ) - n - sharpCoefficient * Real.sqrt n| ≤ K

theorem boundedEdgeError_iff : BoundedEdgeError ↔ BoundedRankDeficit sharpCoefficient := by
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,fun n hn => ?_⟩
    have lo := (abs_le.mp (h n hn)).1
    rw [rank_count hn]
    linarith
  · rintro ⟨K,hK,h⟩
    let base := |(extremalEdges 1 : ℝ) - 1 - sharpCoefficient * Real.sqrt 1|
    let B := K + 1 + sharpCoefficient^2 + base
    have hb : 0 ≤ base := abs_nonneg _
    have hs := sq_nonneg sharpCoefficient
    refine ⟨B,by dsimp [B]; linarith,fun n hn => ?_⟩
    by_cases small : n = 1
    · subst n
      simp only [Nat.cast_one]
      change base ≤ B
      dsimp [B]; linarith
    apply abs_le.mpr
    have lo := h n hn
    rw [rank_count hn] at lo
    have up := surplus_upper (n := n) (by omega)
    unfold surplus at up
    have hx : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne'] at up
    dsimp [B]
    constructor <;> linarith

/-- The quadratic benchmark holds for every connected legal witness,
independently of the finite-seed propagation assertion. -/
theorem rank_cost_lower {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hg : G.Connected) (hd : DistinctLengths G) (hr : 0 < r) (eqr : rank G = r) :
    (r:ℝ)^2/sharpCoefficient^2 ≤ edgeCount G := by
  have hm : 0 < edgeCount G := by
    have := hg.nonempty
    have := Fin.pos_iff_nonempty.mpr this
    unfold rank at eqr
    omega
  have h := rank_le_coefficient hg hd hm
  rw [eqr] at h
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg r) h 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact (div_le_iff₀ (sq_pos_of_pos coefficient_pos)).mpr (by linarith)

/-- Includes attainment to make the meaning of a minimum at each rank explicit. -/
def LinearMinimumError : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, 0 < r → (realizableOrders r).Nonempty ∧
    |(minimumEdges r : ℝ) - (r:ℝ)^2/sharpCoefficient^2| ≤ K*r

theorem linearMinimumError_iff : LinearMinimumError ↔ LinearWitnessCost sharpCoefficient := by
  have attain {r : ℕ} (hr : (realizableOrders r).Nonempty) :
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ DistinctLengths G ∧
        rank G = r ∧ edgeCount G = minimumEdges r := by
    obtain ⟨G,hg,hd,eqr⟩ := (show leastOrder r ∈ realizableOrders r from Nat.sInf_mem hr)
    let costs := {m : ℕ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.Connected ∧ DistinctLengths H ∧ rank H = r ∧ edgeCount H = m}
    have ex : costs.Nonempty := ⟨edgeCount G,leastOrder r,G,hg,hd,eqr,rfl⟩
    exact Nat.sInf_mem ex
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,fun r hr => ?_⟩
    obtain ⟨ok,err⟩ := h r hr
    obtain ⟨n,G,hg,hd,eqr,eqm⟩ := attain ok
    refine ⟨n,G,hg,hd,eqr,?_⟩
    rw [eqm]
    linarith [(abs_le.mp err).2]
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,fun r hr => ?_⟩
    obtain ⟨n,G,hg,hd,eqr,hcost⟩ := h r hr
    have ok : (realizableOrders r).Nonempty := ⟨n,G,hg,hd,eqr⟩
    refine ⟨ok,?_⟩
    obtain ⟨v,H,hc,hD,hR,hm⟩ := attain ok
    have low := rank_cost_lower hc hD hr hR
    rw [hm] at low
    have lemin : minimumEdges r ≤ edgeCount G := Nat.sInf_le ⟨n,G,hg,hd,eqr,rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr low)]
    have high : (minimumEdges r:ℝ) ≤ edgeCount G := by exact_mod_cast lemin
    linarith

/-- The bounded-error equivalence in the second assertion of Corollary 6.2. -/
theorem bounded_edge_error_iff_linear_minimum_error : BoundedEdgeError ↔ LinearMinimumError :=
  boundedEdgeError_iff.trans (bounded_deficit_iff_linear_witness_cost.trans linearMinimumError_iff.symm)

end DistinctCycleLengths
