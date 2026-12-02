module
public import DistinctCycleLengths.OpeningRosterSum
public import DistinctCycleLengths.RootedExistence

/-! Rank entries for the root, charged nodes and children of rigid nodes.
A node has one index throughout the opening and threshold choices. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRoster
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees NetworkBudget
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ)

def rigid (x : V) : Prop := (Q.view x).stats.kind=.rigid
def direct (y : V) : Prop := ∃ x,rigid Q x ∧ y∈children ρ x
def eligible (y : V) : Prop := y=ρ.root ∨ charged ρ Q.data y ∨ direct Q y ∨ (Q.nets y).rank=0
def nodeValue (y : V) : ℕ := if eligible Q y then (Q.nets y).rank else 0
def ranks := RankList.ofLabels (nodeValue Q)
def index (y : V) : Fin (ranks Q).count := Fintype.equivFin V y
theorem index_injective : Function.Injective (index Q) := (Fintype.equivFin V).injective
theorem index_value (y : V) (h : eligible Q y) : (ranks Q).size (index Q y)=(Q.nets y).rank := by
  change nodeValue Q ((Fintype.equivFin V).symm (Fintype.equivFin V y))=_
  rw [Equiv.symm_apply_apply]; simp [nodeValue,h]

variable {Q} {N : V→Network} {x : V}

theorem frame_whole (Z : Frame ρ N x) : Whole Z.graph := by
  have full := Z.expansion.symm.whole (N x).connected
  refine ⟨⟨Z.left,trivial⟩,?_⟩
  intro c ok a _ b _
  let col : Fin Z.n ⊕ Private (fun i => Fin (N (Z.child i).val).insideCount) → Bool
    | .inl x => c x | .inr ⟨i,_⟩ => c (Z.graph i).1
  have mono (i : Fin Z.d) (w : External (Fin (N (Z.child i).val).insideCount)) :
      col (port Z.graph i w)=c (Z.graph i).1 := by
    rcases w with u|w
    · cases u
      · rfl
      · exact (ok i trivial trivial trivial).symm
    · rfl
  exact full.2 col (fun ⟨i,e⟩ _ _ _ => (mono i _).trans (mono i _).symm)
    (.inl a) trivial (.inl b) trivial

theorem children_rank (Q : RootedExpansion ρ) (x : V) :
    (∑y∈children ρ x,(Q.nets y).rank)≤(Q.nets x).rank := by
  cases Q.view x with
  | edge _ leaf => simp [leaf]
  | internal Z =>
    have h := whole_edge_budget Z.graph (frame_whole Z)
    have non : 0≤labelledRank Z.graph := by
      unfold labelledRank; simp only [Fintype.card_fin] at h ⊢; omega
    have b := Z.euler
    exact_mod_cast (show (∑ y∈children ρ x,((Q.nets y).rank:ℤ)) ≤ (Q.nets x).rank by linarith)

variable (Q)
theorem ranks_total (H : DeletionInputs) : (ranks Q).total ≤ 16005*(Q.nets ρ.root).paths := by
  let val (y : V) := (Q.nets y).rank
  let R := univ.filter (rigid Q)
  let C := univ.filter (charged ρ Q.data)
  have cover (y : V) : nodeValue Q y ≤ (if y=ρ.root then val y else 0)+
      (if y∈C then val y else 0)+(∑x∈R,if y∈children ρ x then val y else 0) := by
    by_cases used : eligible Q y
    · simp only [nodeValue,used,ite_true]
      rcases used with root|charge|⟨x,rig,inChild⟩|zero
      · simp [root,val]; omega
      · have mem : y∈C := mem_filter.mpr ⟨mem_univ _,charge⟩
        simp [mem,val]; omega
      · have sta := single_le_sum (f:=fun x => if y∈children ρ x then val y else 0)
          (fun _ _ => Nat.zero_le _) (show x∈R from mem_filter.mpr ⟨mem_univ _,rig⟩)
        simp only [inChild,ite_true] at sta; exact le_trans sta (Nat.le_add_left _ _)
      · simp [zero]
    · simp [nodeValue,used]
  have cap := sum_le_sum (s:=univ) (fun y _ => cover y)
  rw [sum_add_distrib,sum_add_distrib,sum_comm] at cap
  have form (x : V) : (∑ y,if y∈children ρ x then val y else 0)=∑y∈children ρ x,val y := by simp
  have drop : (∑x∈R,∑y∈children ρ x,val y) ≤ ∑x∈C,val x :=
    (sum_le_sum (fun x _ => children_rank Q x)).trans (sum_le_sum_of_subset
      (fun x hx => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hx).2⟩))
  have bound := (rooted_path_budget Q H).1
  have bg : (∑x∈C,val x)≤8002*((Q.nets ρ.root).paths-1) := bound
  have root := (Q.nets ρ.root).rank_lt_paths
  rw [ranks,RankList.total_labels]
  simp only [form] at cap
  have cap' : (∑ y,nodeValue Q y)≤val ρ.root+(∑x∈C,val x)+(∑x∈R,∑y∈children ρ x,val y) := by simpa using cap
  dsimp only [val] at cap' drop bg
  omega

theorem high_nodes (p : V→Prop) (K : ℕ) (qual : ∀x,p x → eligible Q x) :
    (univ.filter (fun x => p x ∧ K<(Q.nets x).rank)).card ≤ (ranks Q).select (K<·) := by
  rw [ranks,RankList.select_labels]
  apply card_le_card
  intro y hy
  obtain ⟨a,b⟩ := (mem_filter.mp hy).2
  simp only [mem_filter,mem_univ,true_and]
  simpa only [nodeValue,qual y a,ite_true] using b

end DistinctCycleLengths.Structure.NetworkRoster
end
