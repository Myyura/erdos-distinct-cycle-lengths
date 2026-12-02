module
public import DistinctCycleLengths.StructureTreeSeparator
public import DistinctCycleLengths.RigidReduction

/-! An explicit width bound for the actual skeleton consisting of a
two-connected rim and the spokes of its apex. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph RigidApex
open scoped Classical
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (Y : SimpleGraph V) [DecidableRel Y.Adj] (site : I → V)

theorem balanced_rigid_skeleton (hY : VertexConnectivity Y 2) (w : Labels Y I → ℕ)
    (cap : ∀ i,3*w i ≤ 2*∑ j,w j) :
    ∃ S : Finset (Labels Y I),
      (3*∑ i ∈ S,w i ≤ 2*∑ i,w i) ∧ (3*∑ i ∈ univ \ S,w i ≤ 2*∑ i,w i) ∧
      ((boundary (skeleton Y site) S).card : ℤ) ≤ 4*rank Y+2 := by
  classical
  obtain ⟨T,sub,tree⟩ := (connected _ (by decide : 0<2) hY).exists_isTree_le
  let miss := Y.edgeFinset \ T.edgeFinset
  let bad := (miss.image (fun e => e.out.1)) ∪ miss.image (fun e => e.out.2)
  have size : (miss.card : ℤ) = rank Y := tree_omissions Y tree sub
  have badSize : bad.card ≤ 2*miss.card := by
    have pu := card_union_le (miss.image (fun e => e.out.1)) (miss.image (fun e => e.out.2))
    have h₁ := card_image_le (s := miss) (f := fun e => e.out.1)
    have h₂ := card_image_le (s := miss) (f := fun e => e.out.2)
    change _ ≤ 2*miss.card
    dsimp [bad]; omega
  let own : Labels Y I → V := Sum.elim (fun e => (ends Y e).1) site
  have near (e : Labels Y I) (x : V) (hit : incident (skeleton Y site) e (some x)) (good : x ∉ bad) :
      x=own e ∨ T.Adj x (own e) := by
    rcases e with e|i
    · change some (ends Y e).1 = some x ∨ some (ends Y e).2 = some x at hit
      rcases hit with eq|eq
      · exact Or.inl (Option.some.inj eq).symm
      · have xeq := Option.some.inj eq
        have inside : e.val ∈ T.edgeFinset := by
          by_contra no
          have m : e.val ∈ miss := mem_sdiff.mpr ⟨Y.mem_edgeFinset.mpr e.property,no⟩
          exact good (mem_union_right _ (xeq ▸ mem_image_of_mem _ m))
        have st : s((ends Y e).1,(ends Y e).2) = e.val := e.val.out_eq
        have a : T.Adj (ends Y e).1 (ends Y e).2 := by
          change s((ends Y e).1,(ends Y e).2) ∈ T.edgeSet
          rw [st]; exact T.mem_edgeFinset.mp inside
        exact Or.inr (xeq ▸ a.symm)
    · change some (site i) = some x ∨ none = some x at hit
      exact Or.inl (Option.some.inj (hit.resolve_right (by simp))).symm
  obtain ⟨S,c,left,right,bd⟩ := balanced_tree_separator T tree (skeleton Y site) bad own w near cap
  refine ⟨S,left,?_,?_⟩
  · convert! right using 1
    congr!
  ·
    have nsub : T.neighborFinset c ⊆ Y.neighborFinset c :=
      fun x hx => (Y.mem_neighborFinset ..).mpr (sub ((T.mem_neighborFinset ..).mp hx))
    have deg := card_le_card nsub
    rw [T.card_neighborFinset_eq_degree,Y.card_neighborFinset_eq_degree] at deg
    have y := degree_upper Y hY c
    omega

end DistinctCycleLengths.Structure
