module
public import DistinctCycleLengths.StructureLabelledExpansion

/-! Both balanced pieces in an expanded rigid centroid are actual parts of
the original labelled graph. The rank-loss estimate includes every connected
component of each part. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph RigidApex TwoTrees Mesh Mesh.Subdivision Mesh.EarCount MetricTrees
open scoped Classical

private theorem source_rank {m n : ℕ} {I : Type*} [DecidableEq I] [Fintype I] (G : Edges m n)
    (own : Fin m → I) (big : 3 ≤ m+1-n) : (m+1-n : ℕ) ≤ (networkPart G own univ).rank := by
  classical
  let P := networkPart G own univ
  have eq : P.edges = univ := by ext; simp [P,networkPart]
  have mpos : 0 < m := by omega
  let e : Fin m := ⟨0,mpos⟩
  have ev := (P.inside e (eq ▸ mem_univ _)).1
  let cc := componentFintype P.ends
  let point : Components P.ends := cl P.ends ⟨_,ev⟩
  have non : Nonempty (Components P.ends) := ⟨point⟩
  have cp : 0 < P.cc := Nat.card_pos
  have vs := card_le_univ P.verts
  have es : P.edges.card=m := by simp [eq]
  change _ ≤ ((P.edges.card : ℤ) - P.verts.card + P.cc)
  simp only [Fintype.card_fin] at vs
  omega

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
variable (g : J → X × X) {D U : J → Type*} [∀ i,Fintype (D i)] [∀ i,Fintype (U i)]
variable (M : (i : J) → D i → External (U i) × External (U i))
variable {m n : ℕ} (ei : Private D ≃ Fin m) (vi : (X ⊕ Private U) ≃ Fin n)

theorem expanded_centroid_cut (hg : Whole g) (hn : ∀ i,Whole (M i))
    (big : 3 ≤ m+1-n)
    (half : ∀ i,2*(Fintype.card (D i)+1-Fintype.card (External (U i))) ≤ m+1-n-1)
    (K : ℤ) (cut : ∀ w : J → ℕ, (∀ i,3*w i ≤ 2*∑ j,w j) →
      ∃ S : Finset J, (3*∑ i ∈ S,w i ≤ 2*∑ i,w i) ∧ (3*∑ i ∈ univ \ S,w i ≤ 2*∑ i,w i) ∧
        ((boundary g S).card : ℤ) ≤ K) :
    let G := labelled ei vi (expand g M)
    ∃ (P R : Part G), Disjoint P.edges R.edges ∧ P.edges ∪ R.edges=univ ∧
      3*P.rank ≤ 2*(m+1-n : ℕ) ∧ 3*R.rank ≤ 2*(m+1-n : ℕ) ∧
      (m+1-n : ℕ) - K ≤ P.rank + R.rank := by
  classical
  let G := labelled ei vi (expand g M)
  let own := edgeOwner ei
  let b := m+1-n
  have conn : Whole (expand g M) :=
    expand_connected g M hg hn
  have full : spans G univ := by
    have cb : connectedOn G univ univ = true := (cut_relabel ei vi _ univ).mpr (by simpa [Whole] using conn)
    simpa [spans] using (cut_iff_vertex G univ).mp cb
  obtain ⟨T,hT,inc⟩ := exists_tree_subset G full
  let w := networkWeight own T
  have weight : ∑ i,w i=b := by
    have eq := chord_weight G own T univ
    have all : (networkPart G own univ).edges = univ := by ext; simp [networkPart]
    rw [all,card_sdiff_of_subset inc,card_univ,Fintype.card_fin] at eq
    have size := ((mem_trees G).mp hT).2
    change ∑ i,networkWeight own T i = m+1-n
    rw [←eq]; omega
  have single (i : J) : 3*w i ≤ 2*∑ j,w j := by
    rw [weight]
    have h := expanded_weight_cap g M ei vi T ((mem_trees G).mp hT).1 i
    change w i ≤ _ at h
    have hi := half i
    dsimp [b]; omega
  obtain ⟨S,lo,hi,bd⟩ := cut w single
  rw [weight] at lo hi
  obtain ⟨dis,cover,left,right,cost⟩ := network_partition G g own (fun x => vi (.inl x))
    (labelled_interface g M ei vi) T (tree_independent G hT) S
  refine ⟨_,_,dis,?_,?_,?_,?_⟩
  · have eq := congrArg Part.edges cover
    change _ = (networkPart G own univ).edges at eq
    apply eq.trans; ext; simp [networkPart]
  · change _ ≤ ((∑ i ∈ S,w i : ℕ) : ℤ) at left
    omega
  · change _ ≤ ((∑ i ∈ univ \ S,w i : ℕ) : ℤ) at right
    omega
  · rw [cover] at cost
    have hr := source_rank G own big
    change (_ : ℤ) ≤ _ at hr
    have bound : ((boundary g S).card - 1 : ℕ) ≤ ((boundary g S).card : ℤ) := by omega
    omega

theorem small_centroid_cut (hg : Whole g) (hn : ∀ i,Whole (M i)) (small : Fintype.card X ≤ 3)
    (big : 3 ≤ m+1-n)
    (half : ∀ i,2*(Fintype.card (D i)+1-Fintype.card (External (U i))) ≤ m+1-n-1) :
    let G := labelled ei vi (expand g M)
    ∃ (P R : Part G), Disjoint P.edges R.edges ∧ P.edges ∪ R.edges=univ ∧
      3*P.rank ≤ 2*(m+1-n : ℕ) ∧ 3*R.rank ≤ 2*(m+1-n : ℕ) ∧
      (m+1-n : ℕ) - (3 : ℤ) ≤ P.rank + R.rank := by
  apply expanded_centroid_cut g M ei vi hg hn big half
  intro w cap
  let b := ∑ i,w i
  obtain ⟨S,_,lo,hi⟩ := balanced_groups w univ (b := b) (by dsimp [b]; omega) (fun i _ => cap i)
  have sum := sum_sdiff (f := w) (subset_univ S)
  have bound := card_le_univ (boundary g S)
  exact ⟨S,hi,by change _ ≤ 2*b; change _ = b at sum; omega,by omega⟩

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
variable (Y : SimpleGraph V) [DecidableRel Y.Adj] (site : I → V)
variable {B W : Labels Y I → Type*} [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable (N : (i : Labels Y I) → B i → External (W i) × External (W i))
variable {m n : ℕ} (e : Private B ≃ Fin m) (v : (Option V ⊕ Private W) ≃ Fin n)

theorem rigid_network_cut (hY : VertexConnectivity Y 2) (connectedN : ∀ i,Whole (N i))
    (big : 3 ≤ m+1-n)
    (half : ∀ i,2*(Fintype.card (B i)+1-Fintype.card (External (W i))) ≤ m+1-n-1) :
    let G := labelled e v (expand (skeleton Y site) N)
    ∃ (P R : Part G), Disjoint P.edges R.edges ∧ P.edges ∪ R.edges=univ ∧
      3*P.rank ≤ 2*(m+1-n : ℕ) ∧ 3*R.rank ≤ 2*(m+1-n : ℕ) ∧
      (m+1-n : ℕ) - (4*RigidApex.rank Y+2) ≤ P.rank + R.rank := by
  classical
  apply expanded_centroid_cut (skeleton Y site) N e v
    (skeleton_connected Y site (connected Y (by decide) hY)) connectedN big half
  intro w cap
  obtain ⟨S,a,b,c⟩ := balanced_rigid_skeleton Y site hY w cap
  exact ⟨S,a,by convert! b using 1,c⟩

end DistinctCycleLengths.Structure
