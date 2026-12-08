module
public import DistinctCycleLengths.RigidEdgePairs

/-! Double-counting incidences between cycles through a marked edge
and the spokes at a maximum-degree vertex. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem marked_degree_from_pairs (h : VertexConnectivity G 3)
    (code : ∀ e f : G.edgeSet, e≠f → apexNumber G ≤ (cyclePairs (ends G) e f).card)
    (e : G.edgeSet) : apexNumber G*maxDegree G ≤ 4*(markedCycles G e).card := by
  classical
  obtain ⟨d,_,v,hv⟩ := max_degree_data G h
  let o (i : G.neighborSet v) := originalEdge G v (.inr i)
  let S := univ.filter (fun i : G.neighborSet v => o i ≠ e)
  have oi : Function.Injective o := fun _ _ eq => Sum.inr.inj ((labels_bijective G v).1 eq)
  have lost : (univ.filter (fun i : G.neighborSet v => o i = e)).card ≤ 1 :=
    card_le_one.mpr (fun a ha b hb => oi ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have sizes := card_filter_add_card_filter_not (s := (univ : Finset (G.neighborSet v))) (fun i => o i=e)
  rw [card_univ,G.card_neighborSet_eq_degree,hv] at sizes
  have enough : maxDegree G ≤ 2*S.card := by
    change _ ≤ 2*(univ.filter (fun i : G.neighborSet v => o i ≠ e)).card
    have sz : (univ.filter (fun i : G.neighborSet v => o i = e)).card + (univ.filter (fun i : G.neighborSet v => o i ≠ e)).card = maxDegree G := by
      convert sizes using 1
    omega
  let T := markedCycles G e
  have count (i : G.neighborSet v) : (cyclePairs (ends G) e (o i)).card =
      ∑ c ∈ T, if o i ∈ c then 1 else 0 := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    congr 1; ext c; simp [cyclePairs,T,markedCycles,actualCycles,and_assoc]
  have per (c : Finset G.edgeSet) (hc : c ∈ T) :
      (∑ i ∈ S, if o i ∈ c then 1 else 0) ≤ 2 := by
    have hz : c ∈ actualCycles G := (mem_filter.mp hc).1
    apply le_trans (sum_le_sum_of_subset (subset_univ S))
    simpa [o] using spoke_use G v hz
  have l : S.card*apexNumber G ≤ ∑ i ∈ S,(cyclePairs (ends G) e (o i)).card := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := S) (f := fun _ => apexNumber G)
      (fun i hi => code _ _ (mem_filter.mp hi).2.symm)
  simp_rw [count] at l
  rw [sum_comm] at l
  have top := l.trans (sum_le_sum (s := T) per)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at top
  have m := Nat.mul_le_mul_left (apexNumber G) enough
  change _ ≤ 4*T.card
  nlinarith only [top,m]

theorem marked_degree (h : VertexConnectivity G 3)
    (code : ∀ e f : G.edgeSet, disjointEdges G e f → sizeRank G-1 ≤ (cyclePairs (ends G) e f).card)
    (e : G.edgeSet) : apexNumber G*maxDegree G ≤ 4*(markedCycles G e).card :=
  marked_degree_from_pairs G h (fun _ _ => all_pairs_lower G h code) e

theorem total_degree (h : VertexConnectivity G 3) :
    apexNumber G*(maxDegree G)^2 ≤ 4*(actualCycles G).card := by
  obtain ⟨d,m,v,hv⟩ := max_degree_data G h
  have rankY := rank_delete G v
  rw [rank_eq_cast G h,hv] at rankY
  change rank (Deleted G v) = _ at rankY
  unfold rank at rankY
  have paths : apexNumber G ≤ (Deleted G v).edgeFinset.card+1-Fintype.card (Off v)+1 := by
    unfold apexNumber; omega
  have cnt := degree_cycle_lower G h v
  rw [hv] at cnt
  have base := (Nat.mul_le_mul_left _ paths).trans cnt
  have quad : (maxDegree G)^2 ≤ 4*(maxDegree G).choose 2 := by
    rw [Nat.choose_two_right]
    let n := maxDegree G
    change n^2 ≤ 4*(n*(n-1)/2)
    have ne : n = (n-1)+1 := by dsimp [n]; omega
    have twice : n*(n-1) ≤ 2*(n*(n-1)/2)+1 := by omega
    have cross : n*(n-1)+n=n^2 := by
      calc _ = n*((n-1)+1) := by ring
           _ = _ := by rw [← ne,pow_two]
    have low : n ≤ n*(n-1)-2 := by
      have hx : 2 ≤ n-1 := by dsimp [n]; omega
      have hy := Nat.mul_le_mul_left n hx
      dsimp [n] at *; omega
    omega
  have z := Nat.mul_le_mul_left (apexNumber G) quad
  nlinarith only [z,base]

end DistinctCycleLengths.RigidApex
