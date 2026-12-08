module

public import DistinctCycleLengths.StructureSeparators
public import DistinctCycleLengths.CutoffSmallRank

/-! Transport of a separated side to the original vertex and edge labels.
The quotient sets of components are equivalent, so an arbitrary disconnected
side has exactly the same integer rank after transport. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Structure TwoTrees
open scoped Classical
noncomputable section
variable {E V D W : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq D] [DecidableEq W]
    {G : E → V × V} {H : D → W × W} (e : E ↪ D) (v : V ↪ W)
    (ends : ∀ i,H (e i) = (v (G i).1,v (G i).2))

def mapPart (P : Part G) : Part H where
  edges := P.edges.map e
  verts := P.verts.map v
  inside i hi := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    rw [ends]
    exact ⟨mem_map_of_mem v (P.inside a ha).1,mem_map_of_mem v (P.inside a ha).2⟩

private def component_map {E V D W : Type*} (G : E → V × V) (H : D → W × W) (e : E → D) (v : V → W)
    (eq : ∀ i,H (e i) = (v (G i).1,v (G i).2)) : Components G → Components H :=
  Quot.lift (fun x => cl H (v x)) (by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact Quot.sound ⟨e i,(congrArg Prod.fst (eq i)).symm,(congrArg Prod.snd (eq i)).symm⟩)

theorem components_transport {E V D W : Type*} (G : E → V × V) (H : D → W × W) (e : E ≃ D) (v : V ≃ W)
    (eq : ∀ i,H (e i) = (v (G i).1,v (G i).2)) : Nonempty (Components G ≃ Components H) := by
  have back : ∀ i,G (e.symm i) = (v.symm (H i).1,v.symm (H i).2) := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [eq]
  refine ⟨⟨component_map G H e v eq,component_map H G e.symm v.symm back,?_,?_⟩⟩
  · intro x; induction x using Quot.inductionOn with | h x => exact congrArg (cl G) (v.symm_apply_apply x)
  · intro x; induction x using Quot.inductionOn with | h x => exact congrArg (cl H) (v.apply_symm_apply x)

omit [DecidableEq E] [DecidableEq V] [DecidableEq D] [DecidableEq W] in
theorem mapPart_rank (P : Part G) : (mapPart e v ends P).rank = P.rank := by
  let Q := mapPart e v ends P
  let ei : ↥P.edges ≃ ↥Q.edges := P.edges.equivMap e
  let vi : ↥P.verts ≃ ↥Q.verts := P.verts.equivMap v
  have eq (a : ↥P.edges) : Q.ends (ei a) = (vi (P.ends a).1,vi (P.ends a).2) := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (ends a.val)
    · exact congrArg Prod.snd (ends a.val)
  have cc : Q.cc=P.cc := (Nat.card_congr (components_transport P.ends Q.ends ei vi eq).some).symm
  change (Q.edges.card:ℤ)-Q.verts.card+Q.cc = _
  rw [cc]; simp [Q,mapPart,Part.rank]

end
end DistinctCycleLengths.Mesh.Cutoff
