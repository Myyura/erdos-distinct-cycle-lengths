module

public import DistinctCycleLengths.V2PrescribedScale

/-! Composition of spectrum clearing, vertex release, and induced
attachment for the prescribed-subgraph proposition. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset SimpleGraph Filter Asymptotics
open scoped Classical Topology
noncomputable section

/-- The finite geometric assertion needed to free space. All reductions
are among actual graphs; inclusion of cycle spectra allows deletion
and reconnection by bridges before relabelling. -/
def VertexRelease : Prop :=
  ∀ {n v R L : ℕ} {G : SimpleGraph (Fin n)}, G.Connected → DistinctLengths G →
    rank G ≤ R → 1 ≤ L → 1 ≤ n-v → (8*R+1)*(L+1) ≤ n-v →
    ∃ K : SimpleGraph (Fin (n-v)), K.Connected ∧ DistinctLengths K ∧
      cycleLengths K ⊆ cycleLengths G ∧ rank G ≤ rank K + 1 + v/L

/-- Given the geometric reduction, the collision cost and space cost are
added at the original order. The bound is uniform in all the graph data. -/
theorem prescribed_at_order_of_release (release : VertexRelease) {n v : ℕ}
    (H : SimpleGraph (Fin v)) (hH : H.Connected) (dh : DistinctLengths H)
    (hn : 0 < n) (hr : 0 < maxRank n) (hs : 64 ≤ prescribedScale n)
    (room : (extremalEdges n:ℝ)/2 + 1 ≤ (n:ℝ)-(v:ℝ))
    {T : ℝ} (hT : 1 < T) (hl : 1 ≤ Real.log T) :
    ∃ A : SimpleGraph (Fin n), A.Connected ∧ DistinctLengths A ∧ Nonempty (H ↪g A) ∧
      (extremalEdges n:ℝ) - edgeCount A ≤ 2+
        ((cycleSets H).filter (fun C => (C.card:ℝ) < prescribedScale n*T)).card +
        9*prescribedScale n*Real.log T/T + 64*v/prescribedScale n := by
  classical
  let s := prescribedScale n
  have sp : 0 < s := by dsimp only [s]; linarith
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨G,dG,extremal⟩ := extremal_attained n
  have conn := extremal_connected dG extremal
  have idG : rank G = maxRank n := by simp [rank,maxRank,extremal]
  obtain ⟨L,hL,target,cap,loss⟩ := prescribed_chunk hr hs room
  obtain ⟨B,sub,hB,dB,sep,cost⟩ := clear_for_attachment conn dG H s T sp hT
  have rb : rank B ≤ maxRank n := by
    rw [← idG]
    apply Nat.sub_le_sub_right
    apply Nat.add_le_add_right
    exact edgeCount_strictMono.monotone sub
  obtain ⟨K,hK,dK,spectra,ranks⟩ := release hB dB rb hL target cap
  have disK := sep.mono_left spectra
  have vlt : v < n := by omega
  obtain ⟨A,hA,dA,embed,size⟩ := attach_after_reduction hK dK hH dh disK (by omega : n-v+v ≤ n)
  refine ⟨A,hA,dA,embed,?_⟩
  rw [extremal] at cost
  have mBound := (prescribed_scale_bounds hn hr).2.1
  have bound := prescribed_collision_loss sp hT.le hl mBound
  have paid : (rank B:ℝ) ≤ rank K+1+((v/L:ℕ):ℝ) := by exact_mod_cast ranks
  have credit : (0:ℝ) ≤ rank H := Nat.cast_nonneg _
  have balance : (edgeCount A:ℝ) + ((n-v:ℕ):ℝ)+v = edgeCount K+edgeCount H+1+n := by
    exact_mod_cast (show edgeCount A + (n-v)+v = edgeCount K+edgeCount H+1+n by omega)
  rw [rank_eq_of_connected hB, rank_eq_of_connected hK] at paid
  rw [rank_eq_of_connected hH] at credit
  change _ ≤ 2+_+9*s*Real.log T/T+64*v/s
  linarith only [cost,bound,paid,credit,balance,loss]

/-- Uniform large-order form. The finite proof works for arbitrary
short-cycle budgets, so no growth condition on k is required. -/
theorem prescribed_eventually_of_release (release : VertexRelease) (v k : ℕ → ℕ)
    (T : ℕ → ℝ) (H : (n : ℕ) → SimpleGraph (Fin (v n)))
    (hv : (fun n => (v n:ℝ)) =o[atTop] (fun n => (extremalEdges n:ℝ)))
    (ht : Tendsto T atTop atTop)
    (graphs : ∀ᶠ n in atTop, (H n).Connected ∧ DistinctLengths (H n) ∧
      ((cycleSets (H n)).filter (fun C => (C.card:ℝ) < prescribedScale n*T n)).card ≤ k n) :
    ∀ᶠ n in atTop, ∃ A : SimpleGraph (Fin n), A.Connected ∧ DistinctLengths A ∧
      Nonempty (H n ↪g A) ∧ (extremalEdges n:ℝ) - edgeCount A ≤ 64*
        (1+(k n:ℝ)+prescribedScale n*Real.log (T n)/(T n)+(v n:ℝ)/prescribedScale n) := by
  filter_upwards [prescribed_eventual_geometry v 64 hv, ht.eventually_ge_atTop (Real.exp 1), graphs]
    with n ⟨hn,hr,_,hs,_,_,room⟩ tl ⟨hH,dH,budget⟩
  have hT : 1 < T n := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le tl
  have logL : 1 ≤ Real.log (T n) := by
    simpa using (Real.log_le_log (Real.exp_pos _) tl)
  obtain ⟨A,hA,dA,embed,loss⟩ := prescribed_at_order_of_release release _ hH dH hn hr hs room hT logL
  refine ⟨A,hA,dA,embed,?_⟩
  have cost0 : 0 ≤ prescribedScale n*Real.log (T n)/(T n) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have budget' : (((cycleSets (H n)).filter (fun C => (C.card:ℝ) < prescribedScale n*T n)).card:ℝ) ≤ k n :=
    Nat.cast_le.mpr budget
  rw [show 9*prescribedScale n*Real.log (T n)/T n = 9*(prescribedScale n*Real.log (T n)/T n) by ring,
    show 64*(v n:ℝ)/prescribedScale n = 64*((v n:ℝ)/prescribedScale n) by ring] at loss
  linarith only [loss,budget',cost0,Nat.cast_nonneg (α := ℝ) (k n)]

end
end DistinctCycleLengths.V2
