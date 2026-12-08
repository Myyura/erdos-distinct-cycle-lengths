module
public import DistinctCycleLengths.CentroidRimVariations

/-! Elementary symmetric sums of path counts over station pairs. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def pairMass (p : I→ℕ) := ∑ t ∈ (univ : Finset I).powersetCard 2,∏ i∈t,p i

theorem ordered_mass (p : I→ℕ) :
    (∑ i,p i*(∑ j∈univ.erase i,p j)) = 2*pairMass p := by
  unfold pairMass
  rw [← sum_ordered_pairs (fun t => ∏ i∈t,p i)]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  simp [Ne.symm (ne_of_mem_erase hj)]

theorem pair_mass_floor (p : I→ℕ) (hp : ∀ i,1≤p i) :
    (Fintype.card I:ℝ)*((Fintype.card I:ℝ)-1) ≤ 2*(pairMass p:ℝ) := by
  have eq := ordered_mass (fun _ : I => 1)
  have lb : pairMass (fun _ : I => 1) ≤ pairMass p :=
    sum_le_sum (fun t _ => prod_le_prod (fun i _ => hp i))
  obtain eq0|pos := Nat.eq_zero_or_pos (Fintype.card I)
  · simp [eq0]
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,card_erase_of_mem (mem_univ _),card_univ] at eq
  have val : Fintype.card I*(Fintype.card I-1) ≤ 2*pairMass p := eq.le.trans (Nat.mul_le_mul_left _ lb)
  have cast := (Nat.cast_le (α:=ℝ)).mpr val
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub pos,Nat.cast_one] using cast

theorem pair_mass_gap (p y : I→ℕ) (dom : ∀ i,y i≤p i) (b : ℕ) (cap : ∀ i,2*y i≤b+1) :
    (∑ i,(p i:ℝ))*((∑ i,(y i:ℝ))-((b:ℝ)+1)/2) ≤ 2*(pairMass p:ℝ) := by
  have single i : (∑ j,(y j:ℝ))-((b:ℝ)+1)/2 ≤ ∑ j∈univ.erase i,(p j:ℝ) := by
    have full := sum_erase_add (s:=univ) (fun j => (y j:ℝ)) (mem_univ i)
    have small : 2*(y i:ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast cap i
    have lifted := sum_le_sum (s:=univ.erase i) (fun j _ => Nat.cast_le (α:=ℝ) |>.mpr (dom j))
    linarith
  rw [sum_mul]
  apply (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (single i) (Nat.cast_nonneg _))).trans
  exact_mod_cast (ordered_mass p).le

end DistinctCycleLengths.Structure
