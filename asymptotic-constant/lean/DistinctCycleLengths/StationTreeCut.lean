module
public import DistinctCycleLengths.StationTreeHull

/-! A heavy set of stations splits between two edge-disjoint tree
packets. The two child masses are between one and two thirds of the parent. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph Structure
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]
variable (T : SimpleGraph V) (ht : T.IsTree) (site : I→V) (w : I→ℕ)

theorem split_group (s : Finset I) (cap : ∀ i∈s,3*w i ≤ 2*∑ j∈s,w j) :
    ∃ a b : Finset I, a ∪ b=s ∧ Disjoint a b ∧ Disjoint (hull T ht site a) (hull T ht site b) ∧
      3*(∑ i∈a,w i) ≤ 2*(∑ i∈s,w i) ∧ 3*(∑ i∈b,w i) ≤ 2*(∑ i∈s,w i) := by
  classical
  let mass (i : I) := if i∈s then w i else 0
  have sum (u : Finset I) : (∑ i∈u,mass i) = ∑ i∈s∩u,w i := by
    change (∑ i∈u,if i∈s then w i else 0) = _
    rw [← sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext i; simp [and_comm]
  have total : (∑ i,mass i)=∑ i∈s,w i := by rw [sum,inter_univ]
  have each (i) : 3*mass i≤2*∑ j,mass j := by
    rw [total]
    by_cases his : i∈s
    · simpa [mass,his] using cap i his
    · simp [mass,his]
  obtain ⟨c,C,l,r⟩ := centroid_groups T ht site mass each
  let U := univ.filter (fun i => branchTag T ht c site i ∈ C)
  let a := s∩U
  let b := s∩(univ \ U)
  have cover : a ∪ b=s := by ext i; simp [a,b]; tauto
  have dj : Disjoint a b := Finset.disjoint_left.mpr fun i hi hb =>
    (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_inter.mp hi).2
  change 3*∑ i∈U,mass i ≤ 2*∑ i,mass i at l
  change 3*∑ i∈univ \ U,mass i ≤ 2*∑ i,mass i at r
  rw [sum,total] at l r
  refine ⟨a,b,cover,dj,hull_split T ht site c (fun y => Sum.inr y ∈ C) ?_ ?_,l,r⟩
  · intro i hi
    by_cases eq : site i=c
    · exact Or.inl eq
    · have h := (mem_filter.mp (mem_inter.mp hi).2).2
      exact Or.inr (by simpa [branchTag,eq] using h)
  · intro i hi
    by_cases eq : site i=c
    · exact Or.inl eq
    · right
      intro hz
      apply (mem_sdiff.mp (mem_inter.mp hi).2).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [branchTag,eq] using hz⟩

end DistinctCycleLengths.Stations
