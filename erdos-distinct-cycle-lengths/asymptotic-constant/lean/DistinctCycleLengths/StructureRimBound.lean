module
public import DistinctCycleLengths.StructureRimCount

/-! Combining the balanced cut of a light rigid centroid with the genuine
numbers of its expanded graph's cycles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {m n : ℕ} {G : Edges m n}
variable (F : Skeleton) (v : Fin F.n)
variable {B W : ApexLabels F.graph v → Type*} [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable (N : (i : ApexLabels F.graph v) → B i → External (W i) × External (W i))
variable (iso : EndpointIso (expand (rim F v) N) G)

include iso in
theorem light_rim_cut_from_pairs (H : ApexInputs) (max : F.graph.degree v=RigidApex.maxDegree F.graph)
    (big : 3≤m+1-n) (hN : ∀ i,Whole (N i)) (nl : ∀ i e,(N i e).1 ≠ (N i e).2)
    (bic : ∀ i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
    (half : ∀ i,2*labelledRank (N i) ≤ labelledRank G-1) :
    ∃ P R : Part G, Disjoint P.edges R.edges ∧ P.edges ∪ R.edges=univ ∧
      3*P.rank ≤ 2*(m+1-n : ℕ) ∧ 3*R.rank ≤ 2*(m+1-n : ℕ) ∧
      (m+1-n : ℕ)-(4*(apexNumber F.graph : ℤ)+2) ≤ P.rank+R.rank ∧
      apexNumber F.graph*(m+1-n)^2 ≤ 64000*(cycles G).card := by
  classical
  let r (i : ApexLabels F.graph v) := Fintype.card (B i)+1-Fintype.card (External (W i))
  let b := m+1-n
  have rankN (i) : (r i : ℤ)=labelledRank (N i) := netrank_nat (N i) (hN i)
  have half' (i) : 2*r i≤ b-1 := by
    have h := half i
    rw [←rankN,labelled_source_rank big] at h
    dsimp [b];omega
  have paths (i) : r i+1 ≤ (terminalPaths N i).card :=
    network_terminal_count (N i) (by simp) (hN i) (nl i) (bic i)
  have total : b = sizeRank F.graph + ∑ i,r i := by
    have h := iso.rank_eq
    rw [rank_expansion,rim_rank,labelled_source_rank big] at h
    simp_rw [←rankN] at h
    exact_mod_cast h.symm
  obtain ⟨pairs,raw⟩ := rim_counts_from_pairs F v H
  have count := centroid_bound (rim F v) N r paths _ _ b pairs raw total (fun i => by have := half' i; omega)
  have orig := output_cycle_count iso
  have vb := degree_lower F.graph F.rigid v
  let : Nonempty (F.graph.neighborSet v) := Fintype.card_pos_iff.mp
    (by rw [F.graph.card_neighborSet_eq_degree];omega)
  have cuts := rigid_network_cut (Deleted F.graph v) (apexSite F.graph v) N iso.edge iso.vertex
    (vertexConnectivity_delete (k := 2) F.graph F.rigid v) hN big half'
  change (∃ P R : Part (labelled iso.edge iso.vertex (expand (rim F v) N)),_) at cuts
  rw [iso.labelled_eq,rim_apex F v max] at cuts
  obtain ⟨P,R,d,e,l,rr,loss⟩ := cuts
  exact ⟨P,R,d,e,l,rr,loss,count.trans (Nat.mul_le_mul_left 64000 orig)⟩

include iso in
theorem light_rim_cut (H : DeletionInputs) (max : F.graph.degree v=RigidApex.maxDegree F.graph)
    (big : 3≤m+1-n) (hN : ∀ i,Whole (N i)) (nl : ∀ i e,(N i e).1 ≠ (N i e).2)
    (bic : ∀ i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
    (half : ∀ i,2*labelledRank (N i) ≤ labelledRank G-1) :
    ∃ P R : Part G, Disjoint P.edges R.edges ∧ P.edges ∪ R.edges=univ ∧
      3*P.rank ≤ 2*(m+1-n : ℕ) ∧ 3*R.rank ≤ 2*(m+1-n : ℕ) ∧
      (m+1-n : ℕ)-(4*(apexNumber F.graph : ℤ)+2) ≤ P.rank+R.rank ∧
      apexNumber F.graph*(m+1-n)^2 ≤ 64000*(cycles G).card :=
  light_rim_cut_from_pairs F v N iso H.apexInputs max big hN nl bic half

end DistinctCycleLengths.Structure
