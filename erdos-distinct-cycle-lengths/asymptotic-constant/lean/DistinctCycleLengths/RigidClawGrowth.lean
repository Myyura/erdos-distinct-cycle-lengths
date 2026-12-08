module
public import DistinctCycleLengths.RigidClawCore

/-! All three added spokes are fresh and share one center. Their lifted
circuits provide the two additional cycles required by the excess gain. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel.Claw
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {M : LinkModel F} (C : M.Claw)

def prior (s : Seg M.inner) : Seg C.model.inner := ⟨.inl s.1,s.2⟩

theorem prior_edge (s : Seg M.inner) : C.model.edge (C.prior s)=M.edge s := rfl

theorem prior_injective : Function.Injective C.prior := by
  intro s t eq;exact M.edge.injective (congrArg C.model.edge eq)

theorem old_edges : Set.range M.edge ⊆ Set.range C.model.edge := by
  rintro _ ⟨s,rfl⟩;exact ⟨C.prior s,rfl⟩

theorem size_increases : Fintype.card (Seg M.inner)<Fintype.card (Seg C.model.inner) := by
  apply Fintype.card_lt_of_injective_not_surjective C.prior C.prior_injective
  intro onto
  obtain ⟨t,eq⟩ := onto (⟨.inr 0,0⟩ : Seg C.model.inner)
  exact Sum.inl_ne_inr (congrArg Sigma.fst eq)

theorem new_leg (i : Fin 3) : C.model.NewLink M (.inr i) := by
  refine ⟨0,?_⟩
  rintro ⟨s,eq⟩
  have same : C.model.edge (C.prior s)=C.model.edge ⟨.inr i,0⟩ := eq
  exact Sum.inl_ne_inr (congrArg Sigma.fst (C.model.edge.injective same))

theorem preserve (triple : ThreeEdgeTheorem) (simple : M.Simple) (p q : Seg M.inner)
    (prior : M.AmbientProperty (M.edge p) (M.edge q)) : C.model.AmbientProperty (M.edge p) (M.edge q) := by
  let t := C.prior p
  let u := C.prior q
  have now : C.model.Simple := C.simple simple
  change C.model.AmbientProperty (C.model.edge t) (C.model.edge u)
  by_cases apart : C.model.Separate t.1 u.1
  · by_contra bad
    have few := C.model.failure_few _ _ bad
    let emb : Fin 3 ↪ C.model.links := ⟨Sum.inr,Sum.inr_injective⟩
    let R := univ.map emb
    have three : R.card=3 := by simp [R]
    have touch (i) (hi : i∈R) : none∈C.model.label i := by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi;exact Sym2.mem_mk_left ..
    have fresh (i) (hi : i∈R) : i≠t.1 ∧ i≠u.1 ∧ C.model.NewLink M i := by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi;exact ⟨Sum.inr_ne_inl,Sum.inr_ne_inl,C.new_leg j⟩
    have more := M.two_more C.model triple now C.old_edges t u apart few R three.ge none touch fresh
    change (M.drawnPairs (M.edge p) (M.edge q)).card+2≤(C.model.drawnPairs (M.edge p) (M.edge q)).card at more
    have ord := C.excess
    change ¬C.model.excess+2≤((C.model.drawnPairs (M.edge p) (M.edge q)).card:ℤ)+maxDegree F.graph at bad
    unfold AmbientProperty at prior;omega
  · exact C.model.ambient_of_weak now (C.model.weak_meeting now t u apart)

end DistinctCycleLengths.RigidApex.LinkModel.Claw
