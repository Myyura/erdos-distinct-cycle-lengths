module

public import DistinctCycleLengths.Survival
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The finite collision-clearing step of Proposition 8.2. For any listed
cycles, independently mark edges, hit each surviving listed cycle once,
and skip bridge deletions to preserve connectivity. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset SimpleGraph
open scoped Classical BigOperators
noncomputable section

private theorem prune {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.Connected) (D : Finset (Edge n)) :
    ∃ H ≤ G, H.Connected ∧ edgeCount G ≤ edgeCount H + D.card ∧
      ∀ C ∈ cycleSets H, C ∈ cycleSets G ∧ Disjoint C D := by
  classical
  induction D using Finset.induction_on generalizing G with
  | empty => exact ⟨G,le_rfl,hg,by simp,fun C hc => ⟨hc,by simp⟩⟩
  | @insert e D he ih =>
    by_cases hb : G.IsBridge e
    · obtain ⟨H,hH,conn,cost,cycles⟩ := ih G hg
      refine ⟨H,hH,conn,by rw [card_insert_of_notMem he]; omega,fun C hc => ?_⟩
      obtain ⟨hG,dis⟩ := cycles C hc
      refine ⟨hG,disjoint_insert_right.mpr ⟨?_,dis⟩⟩
      obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets _).mp hG
      exact fun h => hb.notMem_edges_of_isCycle hp (List.mem_toFinset.mp h)
    · let K := G.deleteEdges {e}
      have hk : K ≤ G := G.deleteEdges_le _
      obtain ⟨H,hH,conn,cost,cycles⟩ := ih K (hg.preconnected.connected_deleteEdges_of_not_isBridge hb)
      have drop : edgeCount G ≤ edgeCount K + 1 := by
        have h := card_le_card_sdiff_add_card (s := G.edgeFinset) (t := ({e} : Finset _))
        simp only [edgeCount]
        calc _ ≤ (G.edgeFinset \ {e}).card + 1 := by simpa using h
             _ = _ := by
               congr 2
               ext a
               simp [K,edgeSet_deleteEdges]
      refine ⟨H,hH.trans hk,conn,by rw [card_insert_of_notMem he]; omega,fun C hc => ?_⟩
      obtain ⟨hK,dis⟩ := cycles C hc
      obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets _).mp hK
      refine ⟨(mem_cycleSets _).mpr ⟨v,p.mapLe hk,hp.mapLe hk,by simp⟩,disjoint_insert_right.mpr ⟨?_,dis⟩⟩
      intro h
      have h' := p.edges_subset_edgeSet (List.mem_toFinset.mp h)
      simp [K,edgeSet_deleteEdges] at h'

private theorem hitting_sample {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Finset (Edge n)))
    (hS : S ⊆ cycleSets G) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ D : Finset (Edge n), (∀ C ∈ S, ∃ e ∈ C, e ∈ D) ∧
      (D.card:ℝ) ≤ (edgeCount G:ℝ)*(1-q) + ∑ C ∈ S, q^C.card := by
  classical
  let E := G.edgeFinset
  let surv (K : Finset (Edge n)) := S.filter (· ⊆ K)
  let score (K : Finset (Edge n)) := ((E \ K).card:ℝ) + (surv K).card
  let W := mass q E
  have wnon (K) : 0 ≤ W K := mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr h1) _)
  have wt := mass_sum q E
  have sumIdentity : (∑ K ∈ E.powerset, score K * W K) =
      (edgeCount G : ℝ)*(1-q) + ∑ C ∈ S, q^C.card := by
    let d (K : Finset (Edge n)) := ∑ e ∈ E, if e ∉ K then W K else 0
    let s (K : Finset (Edge n)) := ∑ C ∈ S, if C ⊆ K then W K else 0
    have eq (K) : score K * W K = d K+s K := by
      have hd : d K = ((E \ K).card : ℝ)*W K := by
        simp only [d,← sum_filter,sum_const,nsmul_eq_mul,sdiff_eq_filter]
      have hs : s K = ((surv K).card : ℝ)*W K := by
        simp [s,surv,← sum_filter,nsmul_eq_mul]
      dsimp only [score]
      rw [hd,hs,add_mul]
    simp_rw [eq]
    rw [sum_add_distrib]
    congr 1
    · dsimp only [d]
      rw [sum_comm]
      exact (sum_congr rfl fun e he => deletion_weight q he).trans (by simp [E,edgeCount]; ring)
    · dsimp only [s]
      rw [sum_comm]
      exact sum_congr rfl fun C hc => survival_weight q (mem_powerset.mp (mem_filter.mp (hS hc)).1)
  obtain ⟨K,_,hmin⟩ := exists_min_image E.powerset score (powerset_nonempty _)
  have best : score K ≤ (edgeCount G:ℝ)*(1-q) + ∑ C ∈ S, q^C.card := by
    rw [← sumIdentity]
    calc score K = ∑ A ∈ E.powerset, score K * W A := by rw [← mul_sum]; simp [W,wt]
         _ ≤ _ := sum_le_sum fun A hA => mul_le_mul_of_nonneg_right (hmin A hA) (wnon A)
  let pick (C : ↥(surv K)) : Edge n := (cycle_nonempty G (hS (mem_filter.mp C.property).1)).choose
  have hpick (C : ↥(surv K)) : pick C ∈ C.val := Classical.choose_spec _
  let extra := (surv K).attach.image pick
  refine ⟨(E \ K) ∪ extra,?_,?_⟩
  · intro C hc
    by_cases sub : C ⊆ K
    · let c : ↥(surv K) := ⟨C,mem_filter.mpr ⟨hc,sub⟩⟩
      exact ⟨pick c,hpick c,mem_union_right _ (mem_image.mpr ⟨c,mem_attach _ _,rfl⟩)⟩
    · obtain ⟨e,he,hn⟩ := not_subset.mp sub
      exact ⟨e,he,mem_union_left _ (mem_sdiff.mpr ⟨mem_powerset.mp (mem_filter.mp (hS hc)).1 he,hn⟩)⟩
  · apply le_trans _ best
    have h : extra.card ≤ (surv K).card := card_image_le.trans_eq card_attach
    have h' := card_union_le (E \ K) extra
    dsimp only [score]
    exact_mod_cast h'.trans (Nat.add_le_add_left h _)

/-- Finite, quantitative form of the marking and connected-deletion argument.
The forbidden family may be any subset of the actual cycle edge sets. -/
theorem clear_cycles_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected)
    (hd : DistinctLengths G) (S : Finset (Finset (Edge n))) (hS : S ⊆ cycleSets G)
    {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ H ≤ G, H.Connected ∧ DistinctLengths H ∧ Disjoint (cycleSets H) S ∧
      (edgeCount G:ℝ) - edgeCount H ≤ (edgeCount G:ℝ)*(1-q) + ∑ C ∈ S, q^C.card := by
  obtain ⟨D,hit,hD⟩ := hitting_sample G S hS hq h1
  obtain ⟨H,sub,conn,cost,surv⟩ := prune G hg D
  refine ⟨H,sub,conn,distinctLengths_mono sub hd,Finset.disjoint_left.mpr (fun {_} hc h => ?_),?_⟩
  · obtain ⟨e,he,hm⟩ := hit _ h
    exact Finset.disjoint_left.mp (surv _ hc).2 he hm
  · have c : (edgeCount G:ℝ) ≤ edgeCount H + (D.card:ℝ) := by exact_mod_cast cost
    linarith

/-- Clear all lengths at least L and a prescribed finite set of shorter
lengths. The exponential tail comes from the injectivity of cycle length. -/
theorem clear_long_and_prescribed {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected)
    (hd : DistinctLengths G) (L : ℕ) (forbidden : Finset ℕ) {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) :
    ∃ H ≤ G, H.Connected ∧ DistinctLengths H ∧
      (∀ C ∈ cycleSets H, C.card < L ∧ C.card ∉ forbidden) ∧
      (edgeCount G:ℝ) - edgeCount H ≤ (edgeCount G:ℝ)*(1-q) + q^L/(1-q) + forbidden.card := by
  classical
  let long := (cycleSets G).filter (fun C => L ≤ C.card)
  let short := (cycleSets G).filter (fun C => C.card < L ∧ C.card ∈ forbidden)
  have inLong {C} (h : C ∈ long) : L ≤ C.card := (mem_filter.mp h).2
  have incl : long ∪ short ⊆ cycleSets G := union_subset (filter_subset _ _) (filter_subset _ _)
  obtain ⟨H,sub,conn,hH,dis,cost⟩ := clear_cycles_connected hg hd _ incl hq h1.le
  refine ⟨H,sub,conn,hH,fun C hc => ?_,?_⟩
  · have cG : C ∈ cycleSets G := by
      obtain ⟨v,p,hp,rfl⟩ := (mem_cycleSets _).mp hc
      exact (mem_cycleSets _).mpr ⟨v,p.mapLe sub,hp.mapLe sub,by simp⟩
    have hn := Finset.disjoint_left.mp dis hc
    have small : C.card < L := by
      by_contra! h
      exact hn (mem_union_left _ (mem_filter.mpr ⟨cG,h⟩))
    exact ⟨small,fun h => hn (mem_union_right _ (mem_filter.mpr ⟨cG,small,h⟩))⟩
  · have inj : Set.InjOn (fun C : Finset (Edge n) => C.card-L) (↑long) := by
      intro C hC B hB eq
      apply cycleSets_injective G hd (mem_filter.mp hC).1 (mem_filter.mp hB).1
      have h := inLong hC; have h' := inLong hB; dsimp at eq; omega
    have geom : (∑ C ∈ long, q^C.card) ≤ q^L/(1-q) := by
      have eq (C) (hc : C ∈ long) : q^C.card = q^L*q^(C.card-L) := by
        rw [← pow_add,Nat.add_sub_of_le (inLong hc)]
      rw [sum_congr rfl eq,← mul_sum,← sum_image (f := fun j => q^j) inj,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun j _ => pow_nonneg hq j)
        (hasSum_geometric_of_lt_one hq h1)) (pow_nonneg hq L)
    have inj' : Set.InjOn card (↑short : Set (Finset (Edge n))) := fun _ hC _ hB =>
      cycleSets_injective G hd (mem_filter.mp hC).1 (mem_filter.mp hB).1
    have sc : short.card ≤ forbidden.card := by
      rw [← card_image_of_injOn inj']
      exact card_le_card (by rintro j hj; obtain ⟨C,hc,rfl⟩ := mem_image.mp hj; exact (mem_filter.mp hc).2.2)
    have bshort : (∑ C ∈ short, q^C.card) ≤ forbidden.card := by
      calc _ ≤ ∑ _C ∈ short, (1:ℝ) := sum_le_sum fun C _ => pow_le_one₀ hq h1.le
           _ ≤ _ := by simpa using (Nat.cast_le.mpr sc : (short.card:ℝ) ≤ forbidden.card)
    have disj : Disjoint long short := Finset.disjoint_left.mpr (fun {_} hc hs =>
      (not_lt_of_ge (inLong hc)) (mem_filter.mp hs).2.1)
    rw [sum_union disj] at cost
    linarith


/-- Taking an exponential survival probability gives the explicit estimate
used in Proposition 8.2 before space is freed for the prescribed graph. -/
theorem clear_long_at_scale {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected)
    (hd : DistinctLengths G) (s T : ℝ) (hs : 0 < s) (hT : 1 < T) (forbidden : Finset ℕ) :
    ∃ H ≤ G, H.Connected ∧ DistinctLengths H ∧
      (∀ C ∈ cycleSets H, (C.card:ℝ) < s*T ∧ C.card ∉ forbidden) ∧
      (edgeCount G:ℝ) - edgeCount H ≤
        (edgeCount G:ℝ)*(2*Real.log T/(s*T)) +
        (1 + s*T/(2*Real.log T))/T^2 + forbidden.card := by
  let p := 2*Real.log T/(s*T)
  have Tpos := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have pp : 0 < p := div_pos (by positivity) (mul_pos hs Tpos)
  let q := Real.exp (-p)
  have qp : 0 < q := Real.exp_pos _
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pp)
  let L := ⌈s*T⌉₊
  have hL : s*T ≤ (L:ℝ) := Nat.le_ceil _
  obtain ⟨H,sub,conn,hH,avoid,cost⟩ := clear_long_and_prescribed hg hd L forbidden qp.le q1
  refine ⟨H,sub,conn,hH,fun C hc => ⟨Nat.lt_ceil.mp (avoid C hc).1,(avoid C hc).2⟩,?_⟩
  have rate : 1-q ≤ p := by linarith [Real.add_one_le_exp (-p)]
  have damp : q^L ≤ 1/T^2 := by
    have eq : p*(s*T) = 2*Real.log T := div_mul_cancel₀ _ (mul_pos hs Tpos).ne'
    have lo := mul_le_mul_of_nonneg_left hL pp.le
    calc q^L = Real.exp ((L:ℝ)*(-p)) := (Real.exp_nat_mul _ _).symm
         _ ≤ Real.exp (-(Real.log T + Real.log T)) := Real.exp_le_exp.mpr (by linarith)
         _ = 1/T^2 := by rw [Real.exp_neg,Real.exp_add,Real.exp_log Tpos]; ring
  have geom : (1-q)⁻¹ ≤ 1+1/p := by
    have v := Real.add_one_le_exp p
    have inv : q * Real.exp p = 1 := by rw [← Real.exp_add]; simp
    have w := mul_le_mul_of_nonneg_left v qp.le
    rw [← one_div,div_le_iff₀ (sub_pos.mpr q1)]
    field_simp
    nlinarith
  have tail : q^L/(1-q) ≤ (1+s*T/(2*Real.log T))/T^2 := by
    rw [div_eq_mul_inv]
    calc q^L*(1-q)⁻¹ ≤ (1/T^2)*(1+1/p) :=
           mul_le_mul damp geom (inv_nonneg.mpr (sub_nonneg.mpr q1.le)) (by positivity)
         _ = _ := by dsimp only [p]; field_simp
  have first := mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (edgeCount G))
  exact cost.trans (add_le_add (add_le_add first tail) le_rfl)


end
end DistinctCycleLengths.V2
