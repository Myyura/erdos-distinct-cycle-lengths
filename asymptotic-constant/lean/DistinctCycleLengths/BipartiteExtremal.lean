module
public import DistinctCycleLengths.StrictDeficit


/-! The bipartite extremal function and the even-slot packing upper bound. -/
@[expose] public section
namespace DistinctCycleLengths
open Finset SimpleGraph Filter Mesh Mesh.Subdivision PackingGeom
open scoped Classical Topology

noncomputable def bipAdmissible (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => G.IsBipartite ∧ DistinctLengths G)

noncomputable def bipEdges (n : ℕ) : ℕ := (bipAdmissible n).sup edgeCount
noncomputable def bipSurplus (n : ℕ) : ℝ := ((bipEdges n:ℝ)-n)/Real.sqrt n

theorem bipEdges_le {n} {G : SimpleGraph (Fin n)} (hb : G.IsBipartite) (hd : DistinctLengths G) :
    edgeCount G ≤ bipEdges n := le_sup (f := edgeCount) (mem_filter.mpr ⟨mem_univ _,hb,hd⟩)

theorem bip_attained (n) : ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ DistinctLengths G ∧
    edgeCount G = bipEdges n := by
  have bot : (⊥ : SimpleGraph (Fin n)).IsBipartite := ⟨Coloring.mk (fun _ => 0) (by simp)⟩
  have ne : (bipAdmissible n).Nonempty := ⟨⊥,mem_filter.mpr ⟨mem_univ _,bot,
    distinctLengths_of_acyclic isAcyclic_bot⟩⟩
  obtain ⟨G,h,e⟩ := exists_mem_eq_sup _ ne edgeCount
  exact ⟨G,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,e.symm⟩

theorem bip_join {V : Type*} {G : SimpleGraph V} (hb : G.IsBipartite) {u v}
    (sep : ¬G.Reachable u v) : (G ⊔ edge u v).IsBipartite := by
  classical
  obtain ⟨c⟩ := hb
  let f (a : V) : Fin 2 := if G.Reachable u a ∧ c u = c v then 1-c a else c a
  refine ⟨Coloring.mk f ?_⟩
  intro a b h
  rcases h with old | bridge
  · have same : G.Reachable u a ↔ G.Reachable u b :=
      ⟨fun p => p.trans old.reachable,fun p => p.trans old.symm.reachable⟩
    have ne := c.valid old
    by_cases hit : G.Reachable u a ∧ c u=c v
    · have h' : G.Reachable u b ∧ c u=c v := ⟨same.mp hit.1,hit.2⟩
      simp only [f,ite_eq_left hit,ite_eq_left h']
      intro eq
      apply ne
      exact sub_right_inj.mp eq
    · have h' : ¬(G.Reachable u b ∧ c u=c v) := fun h => hit ⟨same.mpr h.1,h.2⟩
      simp only [f,ite_eq_right hit,ite_eq_right h']; exact ne
  · have unequal : f u ≠ f v := by
      by_cases eq : c u=c v
      · simp only [f,Reachable.refl,true_and,eq,ite_true,sep,false_and,ite_false]
        generalize c v = t
        fin_cases t <;> decide
      · simp [f,eq]
    have h := ((SimpleGraph.edge_adj u v a b).mp bridge).1
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact unequal
    · exact unequal.symm

theorem bip_connected {n} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)} (hb : G.IsBipartite)
    (hd : DistinctLengths G) (hm : edgeCount G = bipEdges n) : G.Connected := by
  constructor
  intro a b
  by_contra sep
  have ne : a≠b := fun eq => sep (eq ▸ Reachable.refl _)
  have lt := edgeCount_strictMono (lt_sup_edge G a b ne (fun h => sep h.reachable))
  have le := bipEdges_le (bip_join hb sep) (distinctLengths_join sep hd)
  omega

theorem even_walk_iff {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v} (p : G.Walk u v) : Even p.length ↔ c u = c v := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have ne := c.valid huv
    have flip : c u = c w ↔ c v ≠ c w := by
      rw [← Fin.val_eq_val,ne_eq,← Fin.val_eq_val]
      have n : (c u).val ≠ (c v).val := fun eq => ne (Fin.ext eq)
      have := (c u).isLt
      have := (c v).isLt
      have := (c w).isLt
      omega
    rw [Walk.length_cons,Nat.even_add_one,ih,flip]

theorem bip_seed_bound {n} {H : SimpleGraph (Fin n)} (hb : H.IsBipartite) (hc : H.Connected)
    (hd : DistinctLengths H) : (rank H:ℝ) ≤ (sharpCoefficient/Real.sqrt 2)*Real.sqrt (edgeCount H) := by
  by_cases hr : 0 < rank H
  · let G := labelsOf H
    have hcount (j : ℕ) : cycleCount G (j+1) ≤ 1 := count_le_one_of_inj G (labels_distinct hd) _
    have none (j : ℕ) (ho : ¬Odd j) : cycleCount G (j+1) = 0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro c hu
      obtain ⟨v,p,hp,plen⟩ := labels_cycle_card H (mem_filter.mp hu).1
      have ev := (even_walk_iff hb.some p).mpr rfl
      have eq := (mem_filter.mp hu).2
      rw [plen,eq] at ev
      exact ho (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp ev))
    have hs : ∀ᶠ Q : ℕ in atTop, Smooth (I := Unit) (fun _ => edgeCount H)
        (fun _ => n) (fun _ => G) (fun _ => 2) Q := by
      filter_upwards [eventually_ge_atTop 2] with Q hQ t
      let θ := 1/(Q:ℝ)
      have qp : (2:ℝ) ≤ Q := by exact_mod_cast hQ
      have tp : 0 ≤ θ := by dsimp [θ]; positivity
      have t2 : θ ≤ 1/2 := by dsimp [θ]; gcongr
      have sum : (∑ j ∈ range (t+1), (cycleCount G (j+1):ℝ)*slotKernel θ t j) ≤
          ∑ j ∈ range (t+1), if Odd j then slotKernel θ t j else 0 := by
        apply sum_le_sum; intro j _
        by_cases hj : Odd j
        · rw [ite_eq_left hj]
          have sk : 0 ≤ slotKernel θ t j := by unfold slotKernel; positivity [show 0≤1-θ by linarith]
          exact mul_le_of_le_one_left sk (by exact_mod_cast hcount j)
        · simp [hj,none j hj]
      rw [even_slotKernel] at sum
      have p := pow_nonneg (by linarith : 0≤1-2*θ) t
      simpa only [Fintype.sum_unique] using
        (show 2*(∑ j ∈ range (t+1), (cycleCount G (j+1):ℝ)*slotKernel θ t j) ≤ θ by nlinarith [mul_nonneg tp p])
    have conn := labels_connected hc
    have h := packingCriterion _ _ _ _ (fun _ => (cycles_nonempty_iff_rank G conn).mpr hr)
      (fun _ => by norm_num) hs
    have hm : 0<edgeCount H := by
      obtain ⟨v⟩ := hc.nonempty
      have hv := v.isLt
      unfold rank at hr
      omega
    have b := coefficient_of_selections _ _ _ (fun _ => conn) (fun _ => hr) h
      (by simpa only [Fintype.sum_unique] using (mul_pos (by norm_num : (0:ℝ)<2) (Nat.cast_pos.mpr (show 0 < edgeCount H+1-n from hr))))
      (by simpa only [Fintype.sum_unique] using (mul_pos (by norm_num : (0:ℝ)<2) (Nat.cast_pos.mpr hm)))
    simp only [Fintype.sum_unique,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at b
    have sq := (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)))).mp b
    rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have qpos : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc
      _ = (2*(rank H:ℝ))/Real.sqrt 2 := by
        apply (eq_div_iff qpos.ne').mpr
        rw [mul_assoc,← pow_two,Real.sq_sqrt (by norm_num)]
        ring
      _ ≤ _ := by
        apply (div_le_iff₀ qpos).mpr
        change 2 * (rank H:ℝ) ≤ _ at sq
        rw [mul_assoc,mul_comm (Real.sqrt (edgeCount H))]
        exact sq
  · rw [Nat.eq_zero_of_not_pos hr,Nat.cast_zero]
    exact mul_nonneg (div_nonneg coefficient_bounds.1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end DistinctCycleLengths
