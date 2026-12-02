module
public import DistinctCycleLengths.StructureCostTail
public import DistinctCycleLengths.MeshOpenPath
public import DistinctCycleLengths.StationSupport
public import DistinctCycleLengths.StationProjections

/-! Terminal paths have at most one choice per binary chord vector.
Private edge projections of actual station cycles satisfy the joint dimension budget. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.EarCount Mesh.Subdivision MetricTrees TwoTrees
open scoped Classical symmDiff
variable {m n : ℕ}

theorem terminal_paths_le_pow (G : Edges m n) (conn : spans G univ) (u v : Fin n) :
    (pathSets G u v).card ≤ 2^(m+1-n) := by
  obtain ⟨T,hT,_⟩ := exists_tree_subset G conn
  let f (s : Finset (Fin m)) := s \ T
  have boundaryPath (s : Finset (Fin m)) (p : OpenPath G u v s) (w : Fin n) :
      boundary G s w = if w=u ∨ w=v then 1 else 0 := by
    rcases eq_or_ne w u with rfl|hu
    · simp [boundary,p.2.1]
    rcases eq_or_ne w v with rfl|hv
    · simp [boundary,p.2.2.1]
    rcases p.2.2.2 w hu hv with z|z <;> simp [hu,hv,boundary,z,show (2 : ZMod 2)=0 by decide]
  have inj : Set.InjOn f (pathSets G u v) := by
    intro s hs t ht eq
    apply symmDiff_eq_empty.mp
    apply tree_independent G hT
    · intro e he
      by_contra miss
      have same := Finset.ext_iff.mp eq e
      simp [f,miss] at same
      rcases mem_symmDiff.mp he with h|h
      · exact h.2 (same.mp h.1)
      · exact h.2 (same.mpr h.1)
    · intro w
      rw [boundary_symmetric_difference,boundaryPath s (mem_filter.mp hs).2,
        boundaryPath t (mem_filter.mp ht).2,ZModModule.add_self]
  have inc : (pathSets G u v).image f ⊆ (univ \ T).powerset := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (fun e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩)
  have ct := card_le_card inc
  rw [card_image_of_injOn inj,card_powerset,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at ct
  have sz := ((mem_trees G).mp hT).2
  simpa only [show m+1-n=m-T.card by omega] using ct

variable {A V I J : Type*} {B W : I → Type*}
variable [Fintype A] [Fintype V] [Fintype I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable [Fintype J] [DecidableEq A] [DecidableEq I] [∀ i, DecidableEq (B i)]
variable [DecidableEq V] [∀ i,DecidableEq (W i)]
noncomputable def privateEdges (j : I) : Finset (OutE A B) := univ.filter fun e =>
  match e with
  | .inl _ => False
  | .inr z => z.1=j

theorem cycle_projection_budget (tree : A → V × V) (site : I → V)
    (station : (i : I) → B i → External (W i) × External (W i)) (s : J → Finset (OutE A B))
    (actual : ∀ a, Circuit (collapsed tree site station) (s a)) :
    ∃ d : I → ℕ, (∑ i,d i) ≤ 2*binaryRank s ∧ ∀ i,
      (insert ∅ (univ.image (fun j => s j ∩ privateEdges i))).card ≤ 2^(d i) := by
  apply projected_count_budget
  intro a
  apply le_trans _ (occupied_station_count tree site station (actual a))
  apply card_le_card
  intro i hi
  obtain ⟨e,hit⟩ := (mem_filter.mp hi).2
  obtain ⟨he,hp⟩ := mem_inter.mp hit
  cases e with
  | inl _ => simp [privateEdges] at hp
  | inr z =>
    have eq : z.1=i := (mem_filter.mp hp).2
    exact mem_image.mpr ⟨z,mem_toRight.mpr he,eq⟩

end DistinctCycleLengths.Stations
