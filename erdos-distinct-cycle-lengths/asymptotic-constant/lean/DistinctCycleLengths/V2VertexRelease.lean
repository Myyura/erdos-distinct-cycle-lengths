module
public import DistinctCycleLengths.V2VertexChunks
public import DistinctCycleLengths.V2VertexSurgery
public import DistinctCycleLengths.V2PrescribedOrder

/-! Free exactly the requested number of vertices without creating a new cycle
length. Leaves cost no rank. Each full group of L degree-two vertices costs
at most one rank, as does the last incomplete group. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open SimpleGraph Finset VertexChunks
open scoped Classical
noncomputable section

theorem vertex_release : VertexRelease := by
  intro n v R L G hg dG rk hL hq room
  induction v using Nat.strong_induction_on generalizing n with
  | h v ih =>
    by_cases zero : v=0
    · subst v
      exact ⟨G,hg,dG,Set.Subset.rfl,by simp⟩
    have vn : v<n := by omega
    have recurse (k b : ℕ) (hk : 0 < k) (kle : k ≤ v) (U : Finset (Fin n)) (card : U.card=k)
        (edgeBill : (touched G U).card ≤ k+b) (bill : k=v ∨ b+(v-k)/L ≤ v/L) (small : b≤1) :
        ∃ K : SimpleGraph (Fin (n-v)), K.Connected ∧ DistinctLengths K ∧
          cycleLengths K ⊆ cycleLengths G ∧ rank G ≤ rank K+1+v/L := by
      obtain ⟨A,ca,da,sub,loss,ra⟩ := vertex_surgery hg dG rk U card (kle.trans_lt vn) edgeBill
      rcases bill with rfl|next
      · exact ⟨A,ca,da,sub,loss.trans ((Nat.add_le_add_left small _).trans (Nat.le_add_right _ _))⟩
      have eq : n-k-(v-k) = n-v := by omega
      have recur := ih (v-k) (by omega) ca da ra (eq ▸ hq) (eq ▸ room)
      rw [eq] at recur
      obtain ⟨K,ck,dk,sk,lk⟩ := recur
      exact ⟨K,ck,dk,sk.trans sub,by omega⟩
    by_cases leaf : ∃ x, G.degree x ≤ 1
    · obtain ⟨x,hx⟩ := leaf
      exact recurse 1 0 (by omega) (by omega) {x} (by simp)
        (by simpa [touched,G.card_incidenceFinset_eq_degree] using hx)
        (Or.inr (by simpa using Nat.div_le_div_right (show v-1≤v by omega))) (by omega)
    push Not at leaf
    have limit : (8*R+1)*L < n := (Nat.mul_le_mul_left _ (Nat.le_succ L)).trans_lt (room.trans_lt (Nat.sub_lt (by omega) (by omega)))
    obtain ⟨c,big⟩ := big_component hg leaf rk limit
    let k := min L v
    have hk : 0<k := lt_min (by omega) (by omega)
    obtain ⟨U,hU,edgeBill⟩ := choose_chunk c hk ((min_le_left ..).trans_lt big)
    apply recurse k 1 hk (min_le_right ..) U hU edgeBill _ le_rfl
    rcases le_total v L with tiny|full
    · exact Or.inl (min_eq_right tiny)
    · right
      rw [show k=L from min_eq_left full]
      have eq := Nat.div_eq_sub_div (show 0 < L by omega) full
      omega

end
end DistinctCycleLengths.V2
