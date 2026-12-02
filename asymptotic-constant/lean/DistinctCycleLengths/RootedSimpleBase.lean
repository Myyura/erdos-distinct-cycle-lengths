module
public import DistinctCycleLengths.RootedBundle

/-! Connectivity of a simple skeleton after grouping a parallel class.
A remaining third vertex guarantees connectivity after deleting a mark. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I V J X : Type} [Fintype I] [Fintype V] [Fintype J] [Fintype X]
variable {g : I→V×V} {k : J→X×X} (D : Bundling g k) (bi : BiconnectedOn g univ univ)

include D bi in
theorem grouped_bico : BiconnectedOn k univ univ := by
  intro z
  have safe (x : X) : alive (z.map D.vert) (D.vert x) ↔ alive z x := by
    cases z <;> simp [alive]
  have old := bi (z.map D.vert)
  obtain ⟨⟨w,_,hw⟩,agree⟩ := old
  obtain ⟨w,rfl⟩ := D.vert.surjective w
  refine ⟨⟨w,mem_univ _,(safe _).mp hw⟩,?_⟩
  intro c hc x hx y hy
  suffices c (D.vert.symm (D.vert x))=c (D.vert.symm (D.vert y)) by simpa using this
  apply agree (c ∘ D.vert.symm) _ _ ⟨mem_univ _,(safe _).mpr hx.2⟩ _ ⟨mem_univ _,(safe _).mpr hy.2⟩
  intro i _ hl hr
  obtain h|h := D.ends i
  · have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    change D.vert (k (D.tag i)).1=(g i).1 at a
    change D.vert (k (D.tag i)).2=(g i).2 at b
    have eq := hc (D.tag i) (mem_univ _) ⟨mem_univ _,(safe _).mp (a ▸ hl.2)⟩
      ⟨mem_univ _,(safe _).mp (b ▸ hr.2)⟩
    simpa [Function.comp_def,←a,←b] using eq
  · have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    change D.vert (k (D.tag i)).1=(g i).2 at a
    change D.vert (k (D.tag i)).2=(g i).1 at b
    have eq := hc (D.tag i) (mem_univ _) ⟨mem_univ _,(safe _).mp (a ▸ hr.2)⟩
      ⟨mem_univ _,(safe _).mp (b ▸ hl.2)⟩
    simpa [Function.comp_def,←a,←b] using eq.symm

omit [Fintype I] [Fintype V] in
theorem simple_without_connected (big : 3≤Fintype.card X) (biK : BiconnectedOn k univ univ)
    (t : J) : Whole (without k t) := by
  have lo := card_insert_le (k t).1 {(k t).2}
  simp only [card_singleton] at lo
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({(k t).1,(k t).2}:Finset X).card<(univ:Finset X).card by rw [card_univ]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hz
  apply without_whole t
  apply delete_edge k t _ _ ⟨z,hz⟩
  · simpa [Whole,alive] using biK none
  · intro v; simpa [alive] using biK (some v)

include D bi in
theorem simple_bundle_rule (nl : ∀i,(k i).1≠(k i).2) (big : 3≤Fintype.card X)
    (shapes : ∀j,Nonempty (Presented (without k j) (k j).1 (k j).2)) : HoleRule g :=
  bundled_rule D nl (simple_without_connected big (grouped_bico D bi)) (grouped_bico D bi) shapes

end DistinctCycleLengths.NetworkBudget
end
