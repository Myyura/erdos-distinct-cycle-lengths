module
public import DistinctCycleLengths.EvenCircuits
import Mathlib.Algebra.BigOperators.Fin

/-! The chain used in Supplement A. A station consists of two parallel
edges. The extra edge returns from the last station to the first. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Finset Mesh.EarCount Mesh.Subdivision
open scoped Classical

abbrev ChainEdge (j : ℕ) := Option (Fin j × Bool)

def endpoints {j : ℕ} : ChainEdge j → Fin (j+1) × Fin (j+1)
  | none => (Fin.last j, 0)
  | some (i, _) => (i.castSucc, i.succ)

def pair {j : ℕ} (i : Fin j) : Finset (ChainEdge j) :=
  {some (i, false), some (i, true)}

def route {j : ℕ} (b : Fin j → Bool) : Finset (ChainEdge j) :=
  insert none (univ.image (fun i => some (i, b i)))

@[simp] theorem mem_route {j} (b : Fin j → Bool) (i : Fin j) (d : Bool) :
    some (i,d) ∈ route b ↔ d = b i := by
  classical
  simp [route, eq_comm]

private def cut {j : ℕ} (i : Fin j) (v : Fin (j+1)) : ZMod 2 :=
  if v.val ≤ i.val then 1 else 0

private theorem across {j} (i k : Fin j) :
    cut i k.castSucc + cut i k.succ = if k = i then 1 else 0 := by
  unfold cut
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | decide | omega

def flag {E : Type*} [DecidableEq E] (s : Finset E) (e : E) : ZMod 2 :=
  if e ∈ s then 1 else 0

/-- Across the cut after station i, the two station edges have total
parity equal to that of the return edge. -/
theorem station_parity {j} {s : Finset (ChainEdge j)} (hs : Circulation endpoints s) (i : Fin j) :
    flag s none + (flag s (some (i,false)) + flag s (some (i,true))) = 0 := by
  classical
  have h := hs (cut i)
  unfold moment at h
  have expand : (∑ e ∈ s, (cut i (endpoints e).1 + cut i (endpoints e).2)) =
      ∑ e : ChainEdge j, flag s e * (cut i (endpoints e).1 + cut i (endpoints e).2) := by
    simp [flag, ite_mul]
  rw [expand, Fintype.sum_option] at h
  have last : cut i (Fin.last j) = 0 := by simp [cut, Nat.not_le.mpr i.isLt]
  simp only [endpoints, last, zero_add, Fintype.sum_prod_type, Fintype.sum_bool, across] at h
  simpa [cut, mul_ite, sum_add_distrib, add_comm, add_left_comm, add_assoc] using h

private theorem pair_circulation {j} (i : Fin j) : Circulation endpoints (pair i) := by
  intro c
  simp [moment, pair, endpoints, ZModModule.add_self]

private theorem route_circulation {j} (b : Fin j → Bool) : Circulation endpoints (route b) := by
  classical
  intro c
  have inj : Function.Injective (fun i : Fin j => (some (i,b i) : ChainEdge j)) :=
    fun _ _ h => congrArg Prod.fst (Option.some.inj h)
  have h0 := Fin.sum_univ_succ c
  have h1 := Fin.sum_univ_castSucc c
  simp [moment, route, sum_image (fun _ _ _ _ h => inj h), endpoints, sum_add_distrib]
  rw [← h0, add_comm (c (Fin.last j)), ← h1, ZModModule.add_self]

private theorem parity_absent {j} {s : Finset (ChainEdge j)} (hs : Circulation endpoints s)
    (hr : none ∉ s) (i : Fin j) : some (i,false) ∈ s ↔ some (i,true) ∈ s := by
  have h := station_parity hs i
  by_cases a : some (i,false) ∈ s <;> by_cases b : some (i,true) ∈ s <;>
    simp [flag, hr, a, b] at *

private theorem parity_present {j} {s : Finset (ChainEdge j)} (hs : Circulation endpoints s)
    (hr : none ∈ s) (i : Fin j) : some (i,false) ∈ s ↔ some (i,true) ∉ s := by
  have h := station_parity hs i
  by_cases a : some (i,false) ∈ s <;> by_cases b : some (i,true) ∈ s <;>
    simp [flag, hr, a, b, ZModModule.add_self] at *

private theorem circulation_shape {j} {s : Finset (ChainEdge j)} (hn : s.Nonempty)
    (hs : Circulation endpoints s) :
    (∃ i, pair i ⊆ s) ∨ (∃ b, s = route b) := by
  classical
  by_cases hr : none ∈ s
  · right
    let b (i : Fin j) : Bool := decide (some (i,true) ∈ s)
    refine ⟨b, ?_⟩
    ext e
    cases e with
    | none => simp [route, hr]
    | some e =>
      obtain ⟨i,d⟩ := e
      rw [mem_route]
      cases d <;> simp [b, parity_present hs hr i]
  · left
    obtain ⟨e, he⟩ := hn
    cases e with
    | none => exact (hr he).elim
    | some e =>
      obtain ⟨i, d⟩ := e
      refine ⟨i, ?_⟩
      have same := parity_absent hs hr i
      unfold pair
      rw [insert_subset_iff, singleton_subset_iff]
      cases d with
      | false => exact ⟨he, same.mp he⟩
      | true => exact ⟨same.mpr he, he⟩

theorem pair_subset_route_false {j} (i : Fin j) (b : Fin j → Bool) :
    ¬pair i ⊆ route b := by
  intro h
  have f := (mem_route b i false).mp (h (by simp [pair]))
  have t := (mem_route b i true).mp (h (by simp [pair]))
  exact Bool.false_ne_true (f.trans t.symm)

theorem pair_subset_pair {j} {i k : Fin j} (h : pair i ⊆ pair k) : i = k := by
  have := h (show some (i,false) ∈ pair i by simp [pair])
  simpa [pair] using this

theorem route_subset_route {j} {b d : Fin j → Bool} (h : route b ⊆ route d) : b = d := by
  funext i
  exact (mem_route d i _).mp (h ((mem_route b i _).mpr rfl))

/-- The complete cycle classification uses the same undirected multigraph
cycle predicate as the main extremal theorems. -/
theorem chain_cycle_iff {j} (s : Finset (ChainEdge j)) :
    Cycle endpoints s ↔ (∃ i, s = pair i) ∨ (∃ b, s = route b) := by
  classical
  rw [← abstract_circuit_iff]
  constructor
  · rintro ⟨hn, hs, hmin⟩
    rcases circulation_shape hn hs with ⟨i,sub⟩ | r
    · have hp := hmin _ sub (pair_circulation i)
      exact Or.inl ⟨i, (hp.resolve_left (by simp [pair])).symm⟩
    · exact Or.inr r
  · rintro (⟨i,rfl⟩ | ⟨b,rfl⟩)
    · refine ⟨by simp [pair], pair_circulation _, ?_⟩
      intro u sub hu
      by_cases he : u = ∅
      · exact Or.inl he
      · right
        rcases circulation_shape (nonempty_iff_ne_empty.mpr he) hu with ⟨k,hk⟩ | ⟨b,rfl⟩
        · obtain rfl := pair_subset_pair (hk.trans sub)
          exact subset_antisymm sub hk
        · have hn := sub (show none ∈ route b by simp [route])
          simp [pair] at hn
    · refine ⟨by simp [route], route_circulation _, ?_⟩
      intro u sub hu
      by_cases he : u = ∅
      · exact Or.inl he
      · right
        rcases circulation_shape (nonempty_iff_ne_empty.mpr he) hu with ⟨k,hk⟩ | ⟨d,rfl⟩
        · exact (pair_subset_route_false k b (hk.trans sub)).elim
        · rw [route_subset_route sub]

/-- A parametrization of actual cycles, including disjointness and
uniqueness, so that coincident metric lengths retain their multiplicities. -/
noncomputable def chainCycles (j : ℕ) :
    Fin j ⊕ (Fin j → Bool) ≃ {s : Finset (ChainEdge j) // Cycle endpoints s} := by
  classical
  let f : Fin j ⊕ (Fin j → Bool) → {s : Finset (ChainEdge j) // Cycle endpoints s} :=
    Sum.elim (fun i => ⟨pair i, (chain_cycle_iff _).mpr (Or.inl ⟨i,rfl⟩)⟩)
      (fun b => ⟨route b, (chain_cycle_iff _).mpr (Or.inr ⟨b,rfl⟩)⟩)
  apply Equiv.ofBijective f
  constructor
  · intro u v eqn
    have h := congrArg Subtype.val eqn
    cases u with
    | inl i =>
      cases v with
      | inl k => exact congrArg Sum.inl (pair_subset_pair (show pair i = pair k from h).subset)
      | inr b => exact (pair_subset_route_false _ _ (show pair i = route b from h).subset).elim
    | inr b =>
      cases v with
      | inl i => exact (pair_subset_route_false _ _ (show route b = pair i from h).symm.subset).elim
      | inr d => exact congrArg Sum.inr (route_subset_route (show route b = route d from h).subset)
  · rintro ⟨s,hs⟩
    rcases (chain_cycle_iff _).mp hs with ⟨i,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr b,rfl⟩

theorem chain_card (j : ℕ) :
    Nat.card {s : Finset (ChainEdge j) // Cycle endpoints s} = j + 2^j := by
  rw [← Nat.card_congr (chainCycles j), Nat.card_eq_fintype_card]
  simp

noncomputable def edgeLength {j} (x t : ℝ) : ChainEdge j → ℝ
  | none => t - j*x/2
  | some _ => x/2

theorem pair_length {j} (i : Fin j) (x t : ℝ) : ∑ e ∈ pair i, edgeLength x t e = x := by
  simp [pair, edgeLength]

theorem route_length {j} (b : Fin j → Bool) (x t : ℝ) : ∑ e ∈ route b, edgeLength x t e = t := by
  have inj : Function.Injective (fun i : Fin j => (some (i,b i) : ChainEdge j)) :=
    fun _ _ h => congrArg Prod.fst (Option.some.inj h)
  simp [route, edgeLength, sum_image (fun _ _ _ _ h => inj h)]
  ring

theorem total_length (j : ℕ) (x t : ℝ) : ∑ e : ChainEdge j, edgeLength x t e = t + j*x/2 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [edgeLength]
  ring

theorem chain_rank (j : ℕ) : Fintype.card (ChainEdge j) + 1 - Fintype.card (Fin (j+1)) = j+1 := by
  simp [ChainEdge]
  omega

/-- Net profit per inserted chain, after displacing one third of a theta
copy for each short cycle. -/
theorem net_chain_profit (j : ℕ) (x t : ℝ) :
    2*(Fintype.card (ChainEdge j) + 1 - Fintype.card (Fin (j+1)) : ℕ)
      - (∑ e : ChainEdge j, edgeLength x t e) - j/3*(4-3*x/2) = 2+2*j/3-t := by
  rw [chain_rank, total_length]
  push_cast
  ring

end DistinctCycleLengths.V2Completion
