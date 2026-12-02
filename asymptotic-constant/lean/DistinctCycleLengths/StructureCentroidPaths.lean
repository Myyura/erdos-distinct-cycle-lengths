module
public import DistinctCycleLengths.StructureRimBound
public import DistinctCycleLengths.StationPathCount

/-! Quantitative terminal-path budgets of the centroid reduction. All
two-edge changes are counted as distinct lifts in the original expanded
block. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.EarCount MetricTrees
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

theorem ordered_pair_products (p : I→ℕ) :
    (∑ i,p i*(∑ j∈univ.erase i,p j)) = 2*∑ t∈(univ : Finset I).powersetCard 2,∏ j∈t,p j := by
  have sq := sum_pair_products univ p
  have split (i : I) : (p i)^2+p i*(∑ j∈univ.erase i,p j) = p i*(∑ j,p j) := by
    rw [← add_sum_erase _ p (mem_univ i)]
    ring
  have h := sum_congr (s₁:=univ) rfl fun i _ => split i
  simp only [sum_add_distrib,←sum_mul] at h
  rw [←pow_two,sq] at h
  omega

theorem parallel_path_arithmetic (p r : I→ℕ) (b q : ℕ) (total : (∑ i,(r i+1))=b+1)
    (half : ∀i,2*(r i+1)≤b+1) (lower : ∀i,r i+1≤p i)
    (count : (∑ t∈(univ : Finset I).powersetCard 2,∏ i∈t,p i)≤q) :
    (b+1)*(∑ i,p i) ≤ 4*q := by
  have other (i : I) : b+1≤2*(∑ j∈univ.erase i,p j) := by
    have add := add_sum_erase univ (fun j => r j+1) (mem_univ i)
    rw [total] at add
    have up := sum_le_sum (s:=univ.erase i) (fun j _ => lower j)
    have h := half i
    omega
  have sum := sum_le_sum (s:=univ) (fun i _ => Nat.mul_le_mul_left (p i) (other i))
  simp only [←sum_mul,show ∀i : I,p i*(2*∑ j∈univ.erase i,p j)=2*(p i*∑ j∈univ.erase i,p j) from fun i => by ring,←mul_sum] at sum
  rw [ordered_pair_products p] at sum
  nlinarith

variable {X : Type*} {B W : I→Type*} [DecidableEq X] [∀i,Fintype (B i)] [∀i,DecidableEq (W i)]
variable (g : I→X×X) (N : (i:I)→B i→External (W i)×External (W i))

theorem parallel_path_budget (b : ℕ)
    (pair : ∀ i j : I,i≠j → Cycle g {i,j}) (r : I→ℕ) (total : (∑i,(r i+1))=b+1)
    (half : ∀i,2*(r i+1)≤b+1) (lower : ∀i,r i+1≤(terminalPaths N i).card) :
    (b+1)*(∑ i,(terminalPaths N i).card) ≤ 4*(allCycles (expand g N)).card := by
  have contained : (univ : Finset I).powersetCard 2 ⊆ allCycles g := by
    intro t ht
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,pair i j ne⟩
  exact parallel_path_arithmetic _ r b _ total half lower
    ((sum_le_sum_of_subset contained).trans (count_path_lifts g N))

theorem bounded_core_path_budget (r : I→ℕ) (s b : ℕ) (total : b=s+∑i,r i)
    (half : ∀i,2*r i≤b) (lower : ∀i,r i+1≤(terminalPaths N i).card)
    (pair : ∀i j : I,i≠j → 1≤(cyclePairs g i j).card) (large : 6*s ≤ b) :
    b*(∑ i ∈ univ.filter (fun i => 0<r i),(terminalPaths N i).card) ≤ 12*(allCycles (expand g N)).card := by
  let w (i : I) := (terminalPaths N i).card-1
  have lo i : r i≤w i := by have h := lower i; dsimp [w]; omega
  have path i : w i+1=(terminalPaths N i).card := by have h := lower i; dsimp [w]; omega
  have other (i : I) : b≤3*(∑ j∈univ.erase i,w j) := by
    have add := add_sum_erase univ r (mem_univ i)
    have le := sum_le_sum (s:=univ.erase i) (fun j _ => lo j)
    have localHalf := half i
    omega
  have bound := expanded_pair_count g N w (fun i => (path i).le) 1 pair
  rw [one_mul] at bound
  have sum := sum_le_sum (s:=univ) (fun i _ => Nat.mul_le_mul_left (w i) (other i))
  simp only [←sum_mul,show ∀i : I,w i*(3*∑ j∈univ.erase i,w j)=3*(w i*∑ j∈univ.erase i,w j) from fun i => by ring,←mul_sum] at sum
  rw [ordered_pair_products w] at sum
  have twice : (∑ i ∈ univ.filter (fun i => 0<r i),(terminalPaths N i).card) ≤ 2*∑ i,w i := by
    rw [sum_filter,mul_sum]; apply sum_le_sum; intro i _
    split
    · next hp => have h := lo i; have y := path i; omega
    · exact Nat.zero_le _
  nlinarith [Nat.mul_le_mul_left b twice]

end
end DistinctCycleLengths.Structure
