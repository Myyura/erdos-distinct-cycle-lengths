module
public import DistinctCycleLengths.OpeningPassiveParallel

/-! A series frame with only one positive-rank child retains its live
spine. All other children contribute a real terminal path to the new
root stem. A single-edge series skeleton needs no new stem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees Stations NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ} (Z : Frame ρ Q.nets x)

theorem path_no_loop (chain : PathSet Z.graph Z.left Z.right univ) (i : Fin Z.d) : (Z.graph i).1≠(Z.graph i).2 := by
  intro h
  have loop : Circulation Z.graph {i} := fun c => by simp [moment,h,ZModModule.add_self]
  have eq := (path_parity Z.graph Z.distinct chain).2 _ (subset_univ {i}) loop
  simp at eq

theorem only_parallel (chain : PathSet Z.graph Z.left Z.right univ) (i : Fin Z.d) (only : ∀j,j=i) :
    ∀j,SameEnds (Z.graph j) (Z.left,Z.right) := by
  have one : (univ : Finset (Fin Z.d))={i} := by ext j; simp [only j]
  have l := chain.2.1
  have r := chain.2.2.1
  rw [one] at l r
  have atEnd (z : Fin Z.n) (hit : degree Z.graph {i} z=1) : (Z.graph i).1=z ∨ (Z.graph i).2=z := by
    by_contra! fail
    simp [degree,fail.1,fail.2] at hit
  have left := atEnd _ l; have right := atEnd _ r
  intro j
  rw [only j]
  rcases left with h|h <;> rcases right with k|k
  · exact (Z.distinct (h.symm.trans k)).elim
  · exact Or.inl (Prod.ext h k)
  · exact Or.inr (Prod.ext k h)
  · exact (Z.distinct (h.symm.trans k)).elim

theorem path_choice (M : Network) : ∃s,PathSet M.graph (.inl false) (.inl true) s := by
  have h := M.rank_lt_paths
  have pos : 0<(allPaths M.graph (.inl false) (.inl true)).card := by change 0<M.paths; omega
  obtain ⟨s,hs⟩ := card_pos.mp pos
  exact ⟨s,(mem_filter.mp hs).2⟩

def unary_state (i : Fin Z.d) (chain : PathSet Z.graph Z.left Z.right univ)
    (zero : ∀j,j≠i → (Z.next j).rank=0) (active : State Q U scale (Z.child i).val) : State Q U scale x := by
  classical
  by_cases another : ∃j,j≠i
  · let child : Unit ↪ Fin Z.d := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩
    let p (_ : Unit) : State Q U scale (Z.child i).val := active
    let S := active.spine none
    let idx : S.extend.I ≃ ((j:Unit) × ((p j).spine none).I) :=
      ⟨fun a => ⟨(),a⟩,fun z => z.2,fun _ => rfl,by rintro ⟨⟨⟩,z⟩; rfl⟩
    choose R route using fun j => path_choice (Z.next j)
    let raw := StationSpine.unary_transfer Q.nets S Z.next i another Z.distinct chain active.live R (fun j _ => route j)
    let plan := passivePlan Z child p S.extend idx (fun _ => rfl) (fun _ => path_no_loop Z chain i) raw
      (fun _ e b h => StationSpine.unary_source Q.nets Z.next S i another Z.distinct chain active.live R
        (fun j _ => route j) e b h)
    have sum : (∑ j,(Z.next j).rank)=(Z.next i).rank := sum_eq_single i
      (fun j _ ne => zero j ne) (by simp)
    have upper := Z.series_rank chain
    rw [←Z.sum_children] at upper
    change (Q.nets x).rank ≤ ∑j,(Z.next j).rank at upper
    rw [sum] at upper
    apply plan.state
    simpa [child] using Nat.add_le_add_right upper 1
  · have unique (j : Fin Z.d) : j=i := by by_contra ne; exact another ⟨j,ne⟩
    exact parallel_state Z (only_parallel Z chain i unique) (fun j => (unique j).symm ▸ active)

end DistinctCycleLengths.Structure.NetworkRecursion
end
