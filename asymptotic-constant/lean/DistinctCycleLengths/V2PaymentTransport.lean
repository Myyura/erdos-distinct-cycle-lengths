module
public import DistinctCycleLengths.V2CyclePayment
public import DistinctCycleLengths.RigidPathExistence

/-! Reindexing edges, vertices or their orientations leaves an actual cycle
payment unchanged. The simple graph presentation uses the original edge set. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Mesh.EarCount Mesh.Subdivision RigidApex TwoTrees
open scoped Classical
noncomputable section
attribute [local instance 3000] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {E V F U : Type} {g : E → V × V} {h : F → U × U}

structure Relabelling (g : E → V × V) (h : F → U × U) where
  edge : E ≃ F
  vert : V ≃ U
  incidence : ∀ e, SameEnds (onEnds vert (g e)) (h (edge e))

namespace Relabelling
variable (L : Relabelling g h)

def symm : Relabelling h g where
  edge := L.edge.symm
  vert := L.vert.symm
  incidence e := by
    obtain ⟨a,rfl⟩ := L.edge.surjective e
    rw [Equiv.symm_apply_apply]
    rcases L.incidence a with eq|eq
    · left; rw [←eq]; simp [onEnds]
    · right
      have k := congrArg Prod.swap eq
      simp only [Prod.swap_swap] at k
      rw [←k]; simp [onEnds,Prod.swap]

theorem moment_eq (S : Finset E) (c : U → ZMod 2) :
    moment h (S.map L.edge.toEmbedding) c = moment g S (c ∘ L.vert) := by
  simp only [moment,sum_map,Equiv.toEmbedding_apply,Function.comp_apply]
  apply sum_congr rfl
  intro e _
  rcases L.incidence e with eq|eq
  · simp [←eq,onEnds]
  · have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    simp only [onEnds,Prod.fst_swap,Prod.snd_swap] at a b
    rw [a,b,add_comm]

theorem even (S : Finset E) : Circulation h (S.map L.edge.toEmbedding) ↔ Circulation g S := by
  constructor
  · intro ev c
    have e := ev (c ∘ L.vert.symm)
    simpa [L.moment_eq,Function.comp_def] using e
  · intro ev c
    rw [L.moment_eq]
    exact ev _

theorem circuit (S : Finset E) (sc : Circuit g S) : Circuit h (S.map L.edge.toEmbedding) := by
  refine ⟨sc.1.map,(L.even S).mpr sc.2.1,?_⟩
  intro T sub ev
  have eq : (T.map L.edge.symm.toEmbedding).map L.edge.toEmbedding=T := by ext e; simp
  have sub' := map_subset_map.mp (eq ▸ sub)
  have mapped : Circulation h ((T.map L.edge.symm.toEmbedding).map L.edge.toEmbedding) := eq.symm ▸ ev
  rcases sc.2.2 _ sub' ((L.even _).mp mapped) with z|w
  · left;rw [←eq,z,map_empty]
  · right;rw [←eq,w]

def payment (D : Payment g) : Payment h where
  I := D.I
  finite := inferInstance
  label := D.label
  edges i := (D.edges i).map L.edge.toEmbedding
  valid i := L.circuit _ (D.valid i)
  unique := fun _ _ e => D.unique (Finset.map_injective _ e)

include L in
theorem coverage [Fintype E] [Fintype F] [Fintype V] [Fintype U]
    {μ : Fin 2 → ℝ} {A : (Fin 2 → Label) → Prop} : Coverage g μ A → Coverage h μ A := by
  rintro ⟨D,unit,allowed,pay⟩
  refine ⟨L.payment D,?_,allowed,?_⟩
  · intro s e
    obtain ⟨e,rfl⟩ := L.edge.surjective e
    simpa [Payment.load,payment] using unit s e
  · simpa only [Payment.Pays,Payment.height,payment,←Fintype.card_congr L.edge,
      ←Fintype.card_congr L.vert] using pay

end Relabelling

def edgeTag (g : E → V × V) (e : E) : Sym2 V := s((g e).1,(g e).2)

theorem simple_relabelling (nl : ∀ e, (g e).1 ≠ (g e).2) (distinct : Function.Injective (edgeTag g)) :
    Nonempty (Relabelling g (ends (underlying g))) := by
  let tag (e : E) : (underlying g).edgeSet := ⟨edgeTag g e,⟨nl e,e,Or.inl rfl⟩⟩
  have onto : Function.Surjective tag := by
    rintro ⟨z,hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      obtain ⟨_,e,ok⟩ := hz
      exact ⟨e,Subtype.ext (Sym2.mk_eq_mk_iff.mpr ok).symm⟩
  let perm := Equiv.ofBijective tag ⟨fun i j eq => distinct (congrArg Subtype.val eq),onto⟩
  exact ⟨⟨perm,Equiv.refl _,fun e => Sym2.mk_eq_mk_iff.mp (perm e).val.out_eq.symm⟩⟩

end
end DistinctCycleLengths.V2.TwoState
