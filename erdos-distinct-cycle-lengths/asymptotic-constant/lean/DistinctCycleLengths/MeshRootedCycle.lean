module

public import DistinctCycleLengths.MeshEarCount

/-! Forest exchange and the number of simple cycles through one specified edge. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount

open Finset Subdivision
open scoped BigOperators Classical
noncomputable section

variable {m n : ℕ} {G : Edges m n}

theorem basis_omitting {s : Finset (Fin m)} {e : Fin m} (hs : EvenEdges G s) (he : e ∈ s) :
    ∃ b : ForestBasis G, e ∉ b.forest := by
  obtain ⟨b,maximal⟩ := basis_maximal G
  by_cases hf : e ∈ b.forest
  · have exists_chord : ∃ i : Chord b, e ∈ b.fund i := by
      by_contra! avoid
      have z : chi (assemble b (coordinates b s)) e = 0 := by
        rw [chi_assemble]
        exact sum_eq_zero fun i _ => by simp [chi,avoid i]
      rw [reconstruct b hs] at z
      simp [chi,he] at z
    obtain ⟨i,hit⟩ := exists_chord
    let T := insert i.val (b.forest.erase e)
    have ne : i.val ≠ e := fun eq => i.property (eq ▸ hf)
    have eout : e ∉ T := by simp [T,Ne.symm ne]
    have ind : Independent G T := by
      intro a hsub ha
      have inc : coordinates b a ⊆ {i} := by
        intro j hj
        have hj' := hsub (mem_filter.mp hj).2
        rcases mem_insert.mp hj' with h|h
        · exact mem_singleton.mpr (Subtype.ext h)
        · exact (j.property (mem_of_mem_erase h)).elim
      by_cases hi : i ∈ coordinates b a
      · have eq := Subset.antisymm inc (singleton_subset_iff.mpr hi)
        have ident : assemble b {i} = b.fund i := by
          ext f
          simp only [assemble,mem_filter,mem_univ,true_and,sum_singleton]
          by_cases hm : f ∈ b.fund i <;> simp [chi,hm]
        have same := reconstruct b ha
        rw [eq,ident] at same
        exact (eout (hsub (same ▸ hit))).elim
      · have eq := eq_empty_iff_forall_notMem.mpr fun j hj => hi ((mem_singleton.mp (inc hj)) ▸ hj)
        rw [← reconstruct b ha,eq]
        simp [assemble]
    have card : T.card = b.forest.card := by
      rw [show T = insert i.val (b.forest.erase e) from rfl,card_insert_of_notMem
        (fun h => i.property (mem_of_mem_erase h)),card_erase_of_mem hf]
      have := card_pos.mpr ⟨e,hf⟩; omega
    obtain ⟨b',eq⟩ := basis_of_maximum G T ind (fun a ha => card.symm ▸ maximal a ha)
    exact ⟨b',eq ▸ eout⟩
  · exact ⟨b,hf⟩

/-- Fixing one end of the induced chord path gives a distinct cycle through
that cotree edge for every choice of the other end, including itself. -/
theorem cycles_through_bound (hg : isCyclicBlock G = true) (hn : 0 < n)
    {e : Fin m} {s : Finset (Fin m)} (hs : EvenEdges G s) (he : e ∈ s) :
    m + 1 - n ≤ ((cycles G).filter (fun a => e ∈ a)).card ∧
      ((cycles G).filter (fun a => e ∈ a)).Nonempty := by
  obtain ⟨b,hb⟩ := basis_omitting hs he
  let i : Chord b := ⟨e,hb⟩
  let family := (cycles G).filter (fun a => e ∈ a)
  have ex (j : Chord b) : ∃ a ∈ family,
      ∀ x, IsEnd (overlapGraph b) (coordinates b a) x ↔ x = i ∨ x = j := by
    obtain ⟨p⟩ := exists_induced_path (overlap_preconnected b hg i j)
    have hi : i ∈ pathSet p := by
      exact (congrArg (· ∈ pathSet p) p.first).mp (mem_image_of_mem _ (mem_univ 0))
    have hcoord := coordinates_assemble b (pathSet p)
    have hi' : i ∈ coordinates b (assemble b (pathSet p)) := by rwa [hcoord]
    refine ⟨assemble b (pathSet p),mem_filter.mpr
      ⟨(mem_cycles_iff G _).mpr (minimal_cycle (path_minimal b p)),(mem_filter.mp hi').2⟩,?_⟩
    rw [hcoord]
    exact path_ends p
  choose f hf ends using ex
  let code (j : Chord b) : ↥family := ⟨f j,hf j⟩
  have inj : Function.Injective code := by
    intro a z eq
    have h : f a = f z := congrArg Subtype.val eq
    have same (x : Chord b) : (x = i ∨ x = a) ↔ (x = i ∨ x = z) := by
      rw [← ends a,← ends z,h]
    have h₁ := (same a).mp (Or.inr rfl)
    have h₂ := (same z).mpr (Or.inr rfl)
    grind
  have count := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe] at count
  exact ⟨(chords_card b hn).trans count,f i,hf i⟩

end
end DistinctCycleLengths.Mesh.EarCount
