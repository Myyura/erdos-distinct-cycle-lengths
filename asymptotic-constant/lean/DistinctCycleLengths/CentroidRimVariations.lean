module
public import DistinctCycleLengths.StructureRimBound

/-! Counting one or two changed nonreference paths over selected rim
edges in a genuine centroid expansion. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees
open scoped Classical
variable {I X : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]
variable {B W : I → Type*} [∀ i,Fintype (B i)] [∀ i,DecidableEq (W i)]
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))

theorem sum_ordered_pairs (f : Finset I → ℕ) :
    (∑ i,∑ j∈univ.erase i,f {i,j}) = 2*∑ t∈(univ : Finset I).powersetCard 2,f t := by
  let D := (univ : Finset (I×I)).filter (fun z => z.1≠z.2)
  let code (z : I×I) := ({z.1,z.2} : Finset I)
  have first : (∑ i,∑ j∈univ.erase i,f {i,j}) = ∑ z∈D,f (code z) := by
    simp only [D,sum_filter,← univ_product_univ,sum_product,code]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    congr 1
    ext j
    simp [ne_comm]
  have onto (z : I×I) (hz : z∈D) : code z ∈ (univ : Finset I).powersetCard 2 := by
    have ne : z.1≠z.2 := (mem_filter.mp hz).2
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [code,ne]⟩
  have fibers {a b : I} (ab : a≠b) : D.filter (fun z => code z={a,b}) = {(a,b),(b,a)} := by
    ext z
    obtain ⟨i,j⟩ := z
    simp only [D,code,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨ne,eq⟩
      have im : i∈({a,b}:Finset I) := eq ▸ mem_insert_self i _
      have jm : j∈({a,b}:Finset I) := eq ▸ mem_insert_of_mem (mem_singleton_self j)
      simp only [mem_insert,mem_singleton] at im jm
      rcases im with rfl|rfl <;> rcases jm with rfl|rfl <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [ab,Ne.symm ab,pair_comm]
  rw [first,← sum_fiberwise_of_maps_to onto (fun z => f (code z)),mul_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
  rw [fibers ab]
  have diff : (a,b)≠(b,a) := fun eq => ab (congrArg Prod.fst eq)
  simp [diff,code,pair_comm b a,two_mul]

theorem marked_network_pairs (n : I→ℕ) (paths : ∀ i,n i+1≤(terminalPaths N i).card)
    (S : Finset I) (a : ℕ) (count : ∀ i∈S,∀ j,i≠j → a≤(cyclePairs g i j).card) :
    a*(∑ i∈S,n i*(∑ j∈univ.erase i,n j)) ≤ 2*(allCycles (expand g N)).card := by
  let f (t : Finset I) := ((allCycles g).filter (fun s => t⊆s)).card*(∏ i∈t,n i)
  have pair (i j : I) (ne : i≠j) : f {i,j} = (cyclePairs g i j).card*(n i*n j) := by
    simp only [f,prod_insert (by simpa using ne : i∉({j}:Finset I)),prod_singleton]
    congr 2
    ext s
    simp [allCycles,cyclePairs,insert_subset_iff,singleton_subset_iff]
  have per (i) (hi : i∈S) : a*(n i*(∑ j∈univ.erase i,n j)) ≤ ∑ j∈univ.erase i,f {i,j} := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    have ne := (ne_of_mem_erase hj).symm
    rw [pair i j ne]
    exact Nat.mul_le_mul_right _ (count i hi j ne)
  rw [mul_sum]
  apply (sum_le_sum per).trans
  apply (sum_le_sum_of_subset (f:=fun i => ∑ j∈univ.erase i,f {i,j}) (subset_univ S)).trans
  rw [sum_ordered_pairs f]
  exact Nat.mul_le_mul_left 2 (count_variations g N n paths _)

theorem marked_network_singles (n : I→ℕ) (paths : ∀ i,n i+1≤(terminalPaths N i).card)
    (S : Finset I) (a : ℕ) (count : ∀ i∈S,a≤((allCycles g).filter (fun s => i∈s)).card) :
    a*(∑ i∈S,n i) ≤ (allCycles (expand g N)).card := by
  let sets := S.map (⟨_,Finset.singleton_injective⟩ : I ↪ Finset I)
  have bound := count_variations g N n paths sets
  simp [sets,singleton_subset_iff] at bound
  rw [mul_sum]
  exact (sum_le_sum (fun i hi => Nat.mul_le_mul_right _ (count i hi))).trans bound

end DistinctCycleLengths.Structure
