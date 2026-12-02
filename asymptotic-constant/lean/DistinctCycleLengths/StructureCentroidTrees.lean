module
public import DistinctCycleLengths.StructureLoneStation

/-! The initial centroid pruning outputs edge-disjoint connected trees with
private stations. In a bounded simple skeleton each positive-rank child is
retained independently, with its exact rank and its original edge labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees RigidApex Mesh Mesh.Subdivision Stations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} {G : Edges m n}

structure CentroidTrees (G : Edges m n) where
  size : ℕ
  tree : Fin size → EmbeddedTree G
  separate : ∀ i j,i≠j → ∀ e f,(tree i).edge e ≠ (tree j).edge f

namespace CentroidTrees
def rank (T : CentroidTrees G) := ∑ i,((T.tree i).m+1-(T.tree i).n)
def paths (T : CentroidTrees G) := ∑ i,∑ j,(terminalPaths (T.tree i).row.station j).card
def Balanced (T : CentroidTrees G) (b : ℕ) := ∀ i j,2*(T.tree i).row.stationRank j ≤ b-1
def single (t : EmbeddedTree G) : CentroidTrees G := ⟨1,fun _ => t,fun i j h => (h (Subsingleton.elim i j)).elim⟩
@[simp] theorem single_rank (t : EmbeddedTree G) : (single t).rank=t.m+1-t.n := by simp [rank,single]
@[simp] theorem single_paths (t : EmbeddedTree G) : (single t).paths=∑ j,(terminalPaths t.row.station j).card := by simp [paths,single]
end CentroidTrees

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
variable {B W : I→Type} [∀i,Fintype (B i)] [∀i,Fintype (W i)]
variable (g : I→X×X) (N : (i:I)→B i→External (W i)×External (W i))
variable (iso : EndpointIso (expand g N) G) (wn : ∀i,Whole (N i))
    (nl : ∀i,(g i).1≠(g i).2) (nn : ∀i e,(N i e).1≠(N i e).2)
    (bc : ∀i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
include iso wn nl nn bc in
theorem independent_centroid_trees (s S : ℕ) (rs : labelledRank g=(s:ℤ))
    (big : 3≤m+1-n) (half : ∀i,2*labelledRank (N i)≤labelledRank G-1)
    (pair : ∀i j,i≠j → 1≤(cyclePairs g i j).card) {κ : ℝ} (kp : 0≤κ) (sb : s≤S)
    (quad : ((cycles G).card:ℝ) ≤ κ*((m+1-n:ℕ):ℝ)^2) :
    ∃ T : CentroidTrees G,T.rank+s=m+1-n ∧
      (T.paths:ℝ) ≤ (12*κ+(2^(6*S):ℕ))*((m+1-n:ℕ):ℝ) ∧ T.Balanced (m+1-n) := by
  classical
  let r (i : I) := Fintype.card (B i)+1-Fintype.card (External (W i))
  let A := univ.filter (fun i => 0<r i)
  let a := A.equivFin.symm
  let t (i) := loneTree g N iso wn nl nn bc i
  have hd := lone_data g N iso wn nl nn bc
  let T : CentroidTrees G := {
    size := A.card
    tree := fun j => t (a j).val
    separate := by
      intro i j diff e f eq
      obtain ⟨z,hz⟩ := (hd (a i).val).2.2.2.2 e
      obtain ⟨w,hw⟩ := (hd (a j).val).2.2.2.2 f
      have h := iso.edge.injective (hz.symm.trans (eq.trans hw))
      exact diff (a.injective (Subtype.ext (congrArg Sigma.fst h))) }
  have nr (i) : (r i:ℤ)=labelledRank (N i) := netrank_nat (N i) (wn i)
  have rh (i) : 2*r i≤m+1-n-1 := by
    have hi := half i
    rw [←nr,labelled_source_rank big] at hi
    omega
  have total : m+1-n=s+∑i,r i := by
    have eq := iso.rank_eq
    rw [rank_expansion,rs,labelled_source_rank big] at eq
    simp_rw [←nr] at eq
    exact_mod_cast eq.symm
  have sumR : T.rank=∑i,r i := by
    change (∑j,((t (a j).val).m+1-(t (a j).val).n))=_
    apply (sum_congr rfl (fun j _ => show (t (a j).val).m+1-(t (a j).val).n=r (a j).val from (hd _).1)).trans
    rw [a.sum_comp (fun i : A => r i.val),sum_coe_sort,Finset.sum_filter]
    exact sum_congr rfl (fun i _ => by by_cases h : 0<r i <;> simp_all)
  have sumP : T.paths=∑i∈A,(terminalPaths N i).card := by
    change (∑i,∑j,(terminalPaths (t (a i).val).row.station j).card)=_
    apply (sum_congr rfl (fun i _ => show (∑ j,(terminalPaths (t (a i).val).row.station j).card)=(terminalPaths N (a i).val).card from (hd _).2.2.1)).trans
    exact (a.sum_comp (fun i : A => (terminalPaths N i.val).card)).trans (sum_coe_sort A (fun i => (terminalPaths N i).card))
  have source : ((allCycles (expand g N)).card:ℝ)≤κ*((m+1-n:ℕ):ℝ)^2 :=
    le_trans (by exact_mod_cast output_cycle_count iso) quad
  refine ⟨T,by omega,?_,?_⟩
  · rw [sumP]
    exact bounded_center_linear g N wn r (fun _ => rfl) s S _ total (fun i => (rh i).trans (Nat.sub_le ..))
      (fun i => network_terminal_count (N i) (by simp) (wn i) (nn i) (bc i)) pair kp sb source
  · intro i j
    change 2*(t (a i).val).row.stationRank j≤_
    rw [(hd _).2.2.2.1]
    exact rh _
end DistinctCycleLengths.Structure
