module
public import DistinctCycleLengths.BipartiteExtremal
public import DistinctCycleLengths.BipartiteDouble

/-! The sharp bipartite limit at every prescribed order. -/
@[expose] public section
namespace DistinctCycleLengths
open SimpleGraph Finset Filter
open scoped Classical Topology

theorem bipEdges_succ {n : ℕ} (hn : 0 < n) :
    bipEdges n + 1 ≤ bipEdges (n+1) := by
  obtain ⟨G,hb,hd,hsize⟩ := bip_attained n
  let f : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
  let v : Fin n := ⟨0,hn⟩
  let u := Fin.last n
  let H := G.map f
  have hne : u ≠ f v := Ne.symm (Fin.ne_of_lt (Fin.castSucc_lt_last v))
  have notR : ¬H.Reachable u (f v) := by
    apply not_reachable_of_neighborSet_left_eq_empty hne
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨x,_,_,hx,_⟩ := (map_adj f G _ _).mp hw
    exact (Fin.ne_of_lt (Fin.castSucc_lt_last x)) hx
  have hlt := lt_sup_edge H u (f v) hne (fun h => notR h.reachable)
  have hc := edgeCount_strictMono hlt
  have hH : edgeCount H = edgeCount G := by
    simp only [edgeCount, H, edgeFinset_card, ← Nat.card_eq_fintype_card]
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using card_edgeFinset_map f G
  have he := bipEdges_le (bip_join (hb.map f) notR) (distinctLengths_join notR (distinctLengths_map f hd))
  change edgeCount (H ⊔ edge u (f v)) ≤ _ at he
  omega

theorem bip_pad {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    bipEdges a + (n-a) ≤ bipEdges n := by
  induction n,han using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := bipEdges_succ (n := m) (by omega)
    omega

private theorem bip_upper {n : ℕ} (hn : 0<n) :
    bipSurplus n ≤ sharpCoefficient/Real.sqrt 2 +
      (sharpCoefficient/Real.sqrt 2)*sharpCoefficient/Real.sqrt n := by
  let := Fin.pos_iff_nonempty.mp hn
  obtain ⟨G,hb,hd,he⟩ := bip_attained n
  have hc := bip_connected hb hd he
  have rankB := bip_seed_bound hb hc hd
  rw [rank_eq_of_connected hc] at rankB
  let x := Real.sqrt n
  have xp : 0<x := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have xx : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have bound := strict_prescribed_order n hn
  unfold Paper.deficit at bound
  have le := (Nat.cast_le.mpr (edgeCount_le_extremalEdges hd) : (edgeCount G:ℝ) ≤ _)
  have cp := coefficient_bounds.1
  have yb : Real.sqrt (edgeCount G) ≤ x+sharpCoefficient := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨add_nonneg xp.le cp,?_⟩
    change 0 < (n:ℝ) + sharpCoefficient*x - _ at bound
    nlinarith [mul_nonneg xp.le cp,sq_nonneg sharpCoefficient]
  let b := sharpCoefficient / Real.sqrt 2
  have bp : 0≤b := div_nonneg cp (Real.sqrt_nonneg _)
  unfold bipSurplus
  rw [← he]
  change _ / x ≤ b + b*sharpCoefficient/x
  apply (div_le_iff₀ xp).mpr
  rw [add_mul,div_mul_cancel₀ _ xp.ne']
  change _ ≤ b*Real.sqrt (edgeCount G) at rankB
  nlinarith [mul_le_mul_of_nonneg_left yb bp]

set_option maxHeartbeats 600000 in
private theorem bip_lower {a : ℝ} (ha : a < sharpCoefficient / Real.sqrt 2) :
    ∀ᶠ n in atTop, a < bipSurplus n := by
  let C := sharpCoefficient
  let t := Real.sqrt 2
  have ht : 0<t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t^2=2 := Real.sq_sqrt (by norm_num)
  have hC : 0<C := ht.trans_le sqrt_two_le_coefficient
  obtain ⟨b,hb,hbC⟩ := exists_between (max_lt ((lt_div_iff₀ ht).mp ha) hC)
  have ab : a < b/t := (lt_div_iff₀ ht).mpr ((le_max_left _ _).trans_lt hb)
  have bp : 0 < b := (le_max_right _ _).trans_lt hb
  have sqrtTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let q (n : ℕ) := ⌊Real.sqrt n / t⌋₊
  have qtop : Tendsto q atTop atTop := tendsto_nat_floor_atTop.comp (sqrtTop.atTop_div_const ht)
  have sm : Tendsto (fun n : ℕ => 2*b / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrtTop
  obtain ⟨s₀,hgood⟩ := eventually_atTop.mp ((tendsto_order.mp theorem_1_1).1 b hbC)
  filter_upwards [qtop.eventually (eventually_ge_atTop (s₀+2)),eventually_gt_atTop 0,
    sm.eventually_lt_const (sub_pos.mpr ab)] with n hq hn herr
  let p := q n-1
  have pq : p+1=q n := by dsimp [p]; omega
  have pp : 0<p := by dsimp [p]; omega
  have ppos : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have ps : s₀≤p^2 := (show s₀≤p by omega).trans (Nat.le_self_pow (by decide) _)
  have low := hgood (p^2) ps
  let s := p^2
  have ss : (s:ℝ)=(p:ℝ)^2 := Nat.cast_pow ..
  have sp : 0<s := pow_pos pp _
  have sqrtS : Real.sqrt s = p := by rw [ss,Real.sqrt_sq ppos.le]
  have m := strict_prescribed_order s sp
  unfold Paper.deficit at m
  rw [sqrtS] at m
  let x := Real.sqrt n
  have xp : 0<x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have x2 : x^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
  have floorle : (q n:ℝ) ≤ x/t := Nat.floor_le (div_nonneg xp.le ht.le)
  have floorhi : x/t < q n+1 := Nat.lt_floor_add_one _
  have pq' : (p:ℝ)+1=q n := by exact_mod_cast pq
  have nq : 2*((p:ℝ)+1)^2 ≤ n := by
    have sq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (q n)) ht.le)
      ((le_div_iff₀ ht).mp floorle) 2
    rw [mul_pow,ht2,← pq',x2] at sq
    linarith only [sq]
  have fits : s+extremalEdges s ≤ n := by
    have c := mul_le_mul_of_nonneg_right coefficient_bounds.2 ppos.le
    exact_mod_cast (show (s:ℝ)+extremalEdges s ≤ n by nlinarith)
  obtain ⟨G,hd,he⟩ := extremal_attained s
  obtain ⟨B,col,leg,edges⟩ := doubled_graph G hd
  have count := bipEdges_le col leg
  rw [edges,he] at count
  have pad := bip_pad (a := s+extremalEdges s) (by omega) fits
  have fin : (extremalEdges s:ℝ)-s ≤ (bipEdges n:ℝ)-n := by
    have : extremalEdges s + n ≤ bipEdges n + s := by omega
    have cn : (extremalEdges s:ℝ)+n ≤ (bipEdges n:ℝ)+s := by exact_mod_cast this
    linarith only [cn]
  change b < ((extremalEdges s:ℝ)-s)/Real.sqrt s at low
  rw [sqrtS] at low
  have ln := (lt_div_iff₀ ppos).mp low
  have below : b/t-2*b/x ≤ bipSurplus n := by
    change _ ≤ ((bipEdges n:ℝ)-n)/x
    rw [le_div_iff₀ xp,sub_mul,div_mul_cancel₀ _ xp.ne',div_mul_eq_mul_div,mul_div_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left floorhi.le bp.le,fin,ln,congrArg (fun z : ℝ => b*z) pq']
  change 2*b/x < b/t-a at herr
  linarith

/-- Corollary 6.1, with bipartiteness understood as a proper two-coloring. -/
theorem corollary_6_1 : Tendsto bipSurplus atTop (𝓝 (sharpCoefficient/Real.sqrt 2)) := by
  apply tendsto_order.mpr
  refine ⟨fun a => bip_lower,?_⟩
  intro a ha
  have small : Tendsto (fun n : ℕ =>
      (sharpCoefficient/Real.sqrt 2)*sharpCoefficient / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0,small.eventually_lt_const (sub_pos.mpr ha)] with n hn h
  linarith [bip_upper hn]

end DistinctCycleLengths
