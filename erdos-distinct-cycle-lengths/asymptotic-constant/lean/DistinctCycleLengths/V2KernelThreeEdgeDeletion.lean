module
public import DistinctCycleLengths.V2KernelMarkedDeletion

/-! An irreducible three-connected graph survives deletion of three
physical edges without a common endpoint. Every disconnecting triple
must be exactly the star of a cubic vertex. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex ThreeCut
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]

private theorem cut_count (S : Finset X) (F : Finset (Sym2 X))
    (all : ∀ x∈S,∀ y∉S,H.Adj x y → s(x,y)∈F) : (crossEdges H S Sᶜ).card≤F.card := by
  apply card_le_card_of_injOn (fun p : X × X => s(p.1,p.2))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,h⟩ := (cross_mem H).mp hp
    exact all _ hx _ (mem_compl.mp hy) h
  · rintro ⟨x,y⟩ h₁ ⟨a,b⟩ h₂ eq
    obtain ⟨hx,hy,_⟩ := (cross_mem H).mp h₁
    obtain ⟨ha,hb,_⟩ := (cross_mem H).mp h₂
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact ((mem_compl.mp hb) hx).elim

private theorem singleton_cut_eq (rigid : VertexConnectivity H 3) (F : Finset (Sym2 X)) (few : F.card≤3)
    (S : Finset X) (one : S.card=1) (all : ∀ x∈S,∀ y∉S,H.Adj x y → s(x,y)∈F) :
    ∃ v : X, H.degree v=3 ∧ F=H.incidenceFinset v := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp one
  have sub : H.incidenceFinset v⊆F := by
    intro e h
    have he := H.mem_incidenceFinset.mp h
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp he.2
    have vw := H.mk'_mem_incidenceSet_left_iff.mp he
    exact all v (by simp) w (by simpa using vw.ne.symm) vw
  have le := card_le_card sub
  rw [card_incidenceFinset_eq_degree] at le
  have ge := degree_lower H rigid v
  exact ⟨v,by omega,(eq_of_subset_of_card_le sub (by rw [card_incidenceFinset_eq_degree];omega)).symm⟩

/-- A disconnecting set of at most three edges consists of all edges
incident to a single cubic vertex. -/
theorem small_edge_cut_is_cubic_star (rigid : VertexConnectivity H 3) (no : NoThreeCut H)
    (F : Finset (Sym2 X)) (few : F.card≤3) {x y : X} (split : ¬(H.deleteEdges (↑F)).Reachable x y) :
    ∃ v : X,H.degree v=3 ∧ F=H.incidenceFinset v := by
  let S := univ.filter (fun v => (H.deleteEdges (↑F)).Reachable x v)
  have mem (v : X) : v∈S ↔ (H.deleteEdges (↑F)).Reachable x v := by simp [S]
  have xs : x∈S := (mem x).mpr (.refl _)
  have ys : y∈Sᶜ := mem_compl.mpr (fun h => split ((mem y).mp h))
  have cut : ∀ u∈S,∀ v∉S,H.Adj u v → s(u,v)∈F := by
    intro u hu v hv uv
    by_contra kept
    have adj : (H.deleteEdges (↑F)).Adj u v := deleteEdges_adj.mpr ⟨uv,kept⟩
    exact hv ((mem v).mpr (((mem u).mp hu).trans adj.reachable))
  by_cases a : S.card=1
  · exact singleton_cut_eq H rigid F few S a cut
  by_cases b : Sᶜ.card=1
  · apply singleton_cut_eq H rigid F few Sᶜ b
    intro u hu v hv uv
    simpa [Sym2.eq_swap] using cut v (by simpa using hv) u (mem_compl.mp hu) uv.symm
  have lx := card_pos.mpr ⟨_,xs⟩
  have ly := card_pos.mpr ⟨_,ys⟩
  have lower := proper_cut_four H rigid no S (by omega) (by omega)
  have upper := cut_count H S F cut
  omega

theorem nonstar_deletion_connected (rigid : VertexConnectivity H 3) (no : NoThreeCut H)
    (F : Finset (Sym2 X)) (few : F.card≤3) (noStar : ∀ v : X,∃ e∈F,v∉e) :
    (H.deleteEdges (↑F)).Preconnected := by
  intro x y
  by_contra split
  obtain ⟨v,_,eq⟩ := small_edge_cut_is_cubic_star H rigid no F few split
  obtain ⟨e,h,off⟩ := noStar v
  exact off (H.mem_incidenceFinset.mp (eq ▸ h)).2

end
end DistinctCycleLengths.V2.TwoState.Hull
