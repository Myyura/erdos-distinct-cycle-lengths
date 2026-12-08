module
public import DistinctCycleLengths.V2KernelCharacterExtension
public import DistinctCycleLengths.V2XorCatalogue

/-! Exact finite character tests on the edges outside a spanning tree.
Every physical character agrees on all circulations with parity on
some subset of the cotree. A nonzero character needs a nonempty subset. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.Subdivision Mesh.EarCount V2CutCatalogue V2XorCatalogue
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n)

def chordParity (A S : Finset (Fin m)) : ZMod 2 := ∑ e ∈ A,chi S e

theorem chordParity_add (A : Finset (Fin m)) : GlobalCharacter (chordParity A) := by
  intro S T
  simp only [chordParity,global_coordinate _ S T,sum_add_distrib]

private theorem agreement_on_span (fs : List (Fin m × ℕ)) (ξ ψ : Finset (Fin m) → ZMod 2)
    (xa : GlobalCharacter ξ) (pa : GlobalCharacter ψ)
    (gen : ∀ p ∈ fs,ξ (decode m p.2)=ψ (decode m p.2)) :
    ∀ w ∈ span fs,ξ (decode m w)=ψ (decode m w) := by
  induction fs with
  | nil =>
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    simp [global_zero xa,global_zero pa]
  | cons p ps ih =>
    have tail := ih (fun q hq => gen q (List.mem_cons_of_mem _ hq))
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact tail w h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [decode_xor,xa,pa,tail _ hu,gen _ List.mem_cons_self]

theorem cotree_represents_character (tree : Finset (Fin m)) (side : Fin m → Finset (Fin n))
    (cuts : isolates G tree side) (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs,EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree={p.1})
    (cover : ∀ e ∉ tree,e∈fs.map Prod.fst)
    (χ : Finset (Fin m) → ZMod 2) (add : Character G χ) :
    ∃ A : Finset (Fin m), A⊆treeᶜ ∧ ∀ S,Circulation G S → χ S=chordParity A S := by
  let A := treeᶜ.filter (fun e => χ (recover G tree side {e})≠0)
  have subset : A⊆treeᶜ := filter_subset ..
  obtain ⟨ξ,xa,agrees⟩ := extend_character G add
  have gen (p) (hp : p∈fs) : ξ (decode m p.2)=chordParity A (decode m p.2) := by
    let C := decode m p.2
    obtain ⟨ev,proj⟩ := basis p hp
    have circ : Circulation G C := circulation_iff.mpr ev
    have recovered :=  reconstruct G tree side cuts C circ
    change C \ tree={p.1} at proj
    rw [proj] at recovered
    have chord := mem_sdiff.mp (proj ▸ mem_singleton_self p.1)
    have hit : p.1∈A ↔ χ C≠0 := by simp [A,recovered,chord.2]
    have one (a : ZMod 2) (ne : a≠0) : a=1 := by decide +revert
    rw [agrees _ circ]
    change χ C=∑ e ∈ A,chi C e
    by_cases i : p.1∈A
    · rw [sum_eq_single_of_mem p.1 i]
      · simp [chi,chord.1,one _ (hit.mp i)]
      · intro e he ne
        have et := mem_compl.mp (subset he)
        have miss : e∉C := fun inside => ne (mem_singleton.mp (proj ▸ mem_sdiff.mpr ⟨inside,et⟩))
        simp [chi,miss]
    · have zero : χ C=0 := by by_contra z;exact i (hit.mpr z)
      rw [zero]
      symm
      apply sum_eq_zero
      intro e he
      have et := mem_compl.mp (subset he)
      have miss : e∉C := fun inside => i ((mem_singleton.mp (proj ▸ mem_sdiff.mpr ⟨inside,et⟩)) ▸ he)
      simp [chi,miss]
  refine ⟨A,subset,?_⟩
  intro S ev
  obtain ⟨w,hw,hit⟩ := reconstruct_words G tree side cuts fs basis S (circulation_iff.mp ev)
    (fun e _ => cover e)
  rw [←agrees S ev,←hit]
  exact agreement_on_span fs ξ (chordParity A) xa (chordParity_add A) gen w hw

theorem all_character_load_of_cotree {I : Type} [Fintype I] (tree : Finset (Fin m))
    (side : Fin m → Finset (Fin n)) (cuts : isolates G tree side) (fs : List (Fin m × ℕ))
    (basis : ∀ p ∈ fs,EvenEdges G (decode m p.2) ∧ decode m p.2 \ tree={p.1})
    (cover : ∀ e ∉ tree,e∈fs.map Prod.fst) (edges : I → Finset (Fin m))
    (ev : ∀ i,Circulation G (edges i)) (w : I → ℝ)
    (tested : ∀ A⊆treeᶜ,A.Nonempty → 1≤∑ i,if chordParity A (edges i)≠0 then w i else 0)
    (χ : Finset (Fin m) → ZMod 2) (add : Character G χ) (nz : NontrivialCharacter G χ) :
    1≤∑ i,if χ (edges i)≠0 then w i else 0 := by
  obtain ⟨A,subset,same⟩ := cotree_represents_character G tree side cuts fs basis cover χ add
  have ne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨S,es,diff⟩ := nz
    exact diff (by simp [same S es,chordParity])
  exact (tested A subset ne).trans_eq (sum_congr rfl (fun i _ => by rw [same _ (ev i)]))

end
end DistinctCycleLengths.V2.TwoState.Hull
