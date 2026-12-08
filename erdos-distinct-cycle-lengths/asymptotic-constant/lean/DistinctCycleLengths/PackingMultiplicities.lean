module
public import DistinctCycleLengths.Vendor.HypergraphMatching.Indexed
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Turn finitely many rational outcome weights into an indexed
hypergraph with exact loads. Edge copies keep their original labels. -/
@[expose] public section
namespace DistinctCycleLengths.HypergraphMatching
open Finset HadwigerLean
open scoped Classical

theorem common_denominator {E : Type*} [Fintype E] (w : E → ℚ) (hw : ∀ i, 0 ≤ w i)
    (N : ℕ) : ∃ D : ℕ, N < D ∧ ∃ c : E → ℕ, ∀ i, (c i : ℚ) = (D : ℚ)*w i := by
  let V := ∏ i, (w i).den
  let D := (N+1)*V
  have hv : 0 < V := prod_pos fun i _ => (w i).den_pos
  have hd : N < D := by dsimp [D]; nlinarith
  have mult (i) : (w i).den ∣ D :=
    dvd_trans (dvd_prod_of_mem (fun j => (w j).den) (mem_univ i)) (dvd_mul_left ..)
  choose q hq using mult
  refine ⟨D,hd,fun i => q i * (w i).num.natAbs,?_⟩
  intro i
  have hnum := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hw i))
  have hnum' : ((w i).num.natAbs : ℚ) = (w i).num := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hnum
  have den : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).den_ne_zero
  calc
    _ = (q i : ℚ) * (w i).num := by rw [Nat.cast_mul,hnum']
    _ = (((w i).den : ℚ)*q i)*((w i).num/(w i).den) := by field_simp
    _ = _ := by rw [(w i).num_div_den,hq i,Nat.cast_mul]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (edge : E → Finset V) (c : E → ℕ)

def expanded : IndexedHypergraph V (Σ i, Fin (c i)) :=
  ⟨univ,univ,fun i => edge i.1,fun _ _ => subset_univ _⟩

private theorem copy_count (p : E → Prop) [DecidablePred p] :
    ((univ : Finset (Σ i, Fin (c i))).filter (fun i => p i.1)).card =
    ∑ i, if p i then c i else 0 := by
  rw [card_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [*]

theorem expanded_degree (v : V) : (expanded edge c).degree v =
    ∑ i, if v ∈ edge i then c i else 0 := copy_count c (fun i => v ∈ edge i)

theorem expanded_codegree (v u : V) : (expanded edge c).codegree v u =
    ∑ i, if v ∈ edge i ∧ u ∈ edge i then c i else 0 := copy_count c (fun i => v ∈ edge i ∧ u ∈ edge i)

theorem integral_loads {E : Type*} [Fintype E] (w : E → ℚ) (c : E → ℕ) (D : ℕ)
    (hc : ∀ i, (c i : ℚ) = D*w i) (p : E → Prop) [DecidablePred p] :
    ((∑ i, if p i then c i else 0 : ℕ) : ℚ) = D*(∑ i, if p i then w i else 0) := by
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [hc]

theorem project_matching [DecidableEq E] (M : Finset (Σ i, Fin (c i)))
    (hm : (expanded edge c).IsMatching M) :
    Set.Pairwise (↑(M.image Sigma.fst) : Set E) (fun i j => Disjoint (edge i) (edge j)) ∧
    (M.image Sigma.fst).biUnion edge = (expanded edge c).covered M := by
  constructor
  · rintro a ha b hb hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact hm.2 hi hj (fun eq => hne (congrArg Sigma.fst eq))
  · ext v
    simp [HadwigerLean.IndexedHypergraph.covered, expanded]

end DistinctCycleLengths.HypergraphMatching
