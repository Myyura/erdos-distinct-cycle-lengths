module
public import DistinctCycleLengths.NetworkTerminalRank
public import DistinctCycleLengths.StructureGraphIso
public import DistinctCycleLengths.StationPathParity

/-! Path counts for actual series and parallel node expansions of a rooted network. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset Mesh Mesh.EarCount Mesh.Subdivision RigidApex Structure TwoTrees
open scoped Classical
variable {E V F X : Type*} [Fintype E] [Fintype V] [Fintype F] [Fintype X] [DecidableEq V] [DecidableEq X]

omit [Fintype V] [Fintype X] in
theorem path_iso_le {g : E→V×V} {k : F→X×X} (L : EndpointIso g k) (u v : V) :
    (allPaths g u v).card ≤ (allPaths k (L.vertex u) (L.vertex v)).card := by
  let f (s : ↥(allPaths g u v)) := s.val.map L.edge.toEmbedding
  have mem (s : ↥(allPaths g u v)) : f s ∈ allPaths k (L.vertex u) (L.vertex v) := by
    have h := (mem_filter.mp s.property).2
    have conn : ColorConnected k (f s) := by
      refine ⟨h.1.1.map,?_⟩
      intro c align i hi j hj
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
      have eq := h.1.2 (c ∘ L.vertex) (fun d hd => by
        have := align (L.edge d) (mem_map_of_mem _ hd)
        simpa [← L.incidence,onEnds] using this) a ha b hb
      simpa [←L.incidence,onEnds] using eq
    have deg (t : V) : degree k (f s) (L.vertex t)=degree g s.val t := by
      simp [f,degree,←L.incidence,onEnds]
    refine mem_filter.mpr ⟨mem_univ _,conn,(deg u).trans h.2.1,(deg v).trans h.2.2.1,?_⟩
    intro z zu zv
    obtain ⟨z,rfl⟩ := L.vertex.surjective z
    rw [deg]
    exact h.2.2.2 _ (fun e => zu (congrArg _ e)) (fun e => zv (congrArg _ e))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
    (fun s : ↥(allPaths g u v) => (⟨f s,mem s⟩ : ↥(allPaths k (L.vertex u) (L.vertex v))))
    (fun _ _ eq => Subtype.ext (map_injective L.edge.toEmbedding (congrArg Subtype.val eq)))

variable {I W : Type*} {B Z : I→Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
variable [∀ i,Fintype (B i)] [∀ i,DecidableEq (Z i)]
variable (g : I → W×W) (N : (i : I) → B i → External (Z i) × External (Z i)) (u v : W)

theorem paths_series (star : PathSet g u v univ) :
    (∏ i,(terminalPaths N i).card) ≤ (allPaths (expand g N) (.inl u) (.inl v)).card :=
  (single_le_sum (f:=fun s => ∏ i∈s,(terminalPaths N i).card) (fun _ _ => Nat.zero_le _)
    (show univ ∈ allPaths g u v from mem_filter.mpr ⟨mem_univ _,star⟩)).trans (count_open_lifts g N u v)

omit [Fintype I] [DecidableEq I] in
private theorem singleton_path {i : I} (ne : u≠v) (edge : SameEnds (g i) (u,v)) : PathSet g u v {i} := by
  have connected : ColorConnected g {i} := ⟨by simp,fun _ _ a ha b hb => by
    obtain rfl := mem_singleton.mp ha; obtain rfl := mem_singleton.mp hb; rfl⟩
  refine ⟨connected,?_,?_,?_⟩
  · rcases edge with h|h <;> simp [degree,h,Ne.symm ne]
  · rcases edge with h|h <;> simp [degree,h,ne]
  · intro w hu hv
    left
    rcases edge with h|h <;> simp [degree,h,Ne.symm hu,Ne.symm hv]

theorem paths_parallel (ne : u≠v) (poles : ∀ i,SameEnds (g i) (u,v)) :
    (∑ i,(terminalPaths N i).card) ≤ (allPaths (expand g N) (.inl u) (.inl v)).card := by
  let one : I ↪ Finset I := ⟨fun i => {i},singleton_injective⟩
  have sub : univ.map one ⊆ allPaths g u v := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_map.mp hs
    exact mem_filter.mpr ⟨mem_univ _,singleton_path g u v ne (poles i)⟩
  apply le_trans _ (count_open_lifts g N u v)
  have le := sum_le_sum_of_subset (f:=fun s => ∏ i∈s,(terminalPaths N i).card) sub
  simpa [one] using le

end DistinctCycleLengths.NetworkBudget
end
