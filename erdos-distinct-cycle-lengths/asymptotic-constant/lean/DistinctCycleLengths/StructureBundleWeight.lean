module
public import DistinctCycleLengths.StructureParallelGroups

/-! Each child's chord weight in a fixed spanning tree is at least its
connected Euler rank. This holds for a whole parallel bundle as well. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees MetricTrees
open scoped Classical
variable {A X : Type*} {m n : ℕ} {g : A → X × X} {G : Edges m n}

theorem EndpointIso.labelled_eq (L : EndpointIso g G) : labelled L.edge L.vertex g = G := by
  funext e
  obtain ⟨a,rfl⟩ := L.edge.surjective e
  simpa only [labelled_apply,onEnds] using L.incidence a

variable {I : Type*} [DecidableEq I] {B W : I → Type*} [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable (k : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))
variable (iso : EndpointIso (expand k N) G)

theorem network_weight_floor (T : Finset (Fin m)) (ind : Mesh.EarCount.Independent G T) (i : I) :
    labelledRank (N i) ≤ (networkWeight (edgeOwner iso.edge) T i : ℤ) := by
  classical
  let f : B i ↪ Fin m := ⟨fun b => iso.edge ⟨i,b⟩,fun a b eq => by simpa using iso.edge.injective eq⟩
  let inside := (univ : Finset (B i)).filter (fun b => f b ∈ T)
  let A := inside.map f
  let embed (z : External (W i)) := iso.vertex (port k i z)
  let U := (univ : Finset (External (W i))).image embed
  have non : embed (.inl false) ∈ U := mem_image_of_mem _ (mem_univ _)
  have sub : A ⊆ T := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_map.mp (show e ∈ inside.map f from he)
    exact (mem_filter.mp hb).2
  have ends (b : B i) : G (f b) = (embed (N i b).1,embed (N i b).2) := (iso.incidence ⟨i,b⟩).symm
  have supported : support G A ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨b,_,rfl⟩ := mem_map.mp (show e ∈ inside.map f from he)
      rw [ends]; exact mem_image_of_mem _ (mem_univ _)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨b,_,rfl⟩ := mem_map.mp (show e ∈ inside.map f from he)
      rw [ends]; exact mem_image_of_mem _ (mem_univ _)
  have bound := Mesh.EarCount.independent_card supported non (fun s hs => ind s (hs.trans sub))
  have umax := card_image_le (s := (univ : Finset (External (W i)))) (f := embed)
  have upos := card_pos.mpr (show U.Nonempty from ⟨_,non⟩)
  change U.card ≤ _ at umax
  rw [card_univ] at umax
  rw [show A.card=inside.card from card_map _] at bound
  have weights := labelled_weight iso.edge T i
  have both := card_filter_add_card_filter_not (s := (univ : Finset (B i))) (p := fun b => f b ∈ T)
  change inside.card + _ = _ at both
  rw [card_univ] at both
  change networkWeight (edgeOwner iso.edge) T i = ((univ : Finset (B i)).filter (fun b => f b ∉ T)).card at weights
  unfold labelledRank
  omega

end DistinctCycleLengths.Structure
