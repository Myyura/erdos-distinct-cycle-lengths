module
public import DistinctCycleLengths.StationCyclePair
public import DistinctCycleLengths.MeshBlockEmbed
public import DistinctCycleLengths.MeshOpenPath

/-! The internal cycles of a station with block closure inject into
unordered pairs of different terminal paths. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.EarCount Mesh.Subdivision MetricTrees
open scoped Classical symmDiff
variable {m n : ℕ} (G : Edges m n) (u v : Fin n)

theorem cycle_as_path_pair (ne : u≠v) (block : isCyclicBlock (addClosingEdge G u v)=true)
    (conn : spans G univ) {c : Finset (Fin m)} (hc : c ∈ cycles G) :
    ∃ s ∈ pathSets G u v, ∃ t ∈ pathSets G u v, s≠t ∧ s ∆ t=c := by
  let H := addClosingEdge G u v
  let mC := c.map (Fin.succEmb m)
  have hit : mC ∈ cycles H := (mem_cycles_iff ..).mpr (BlockSplit.cycle_of_embedding G H
    (Fin.succEmb m) (Function.Embedding.refl _) (fun _ => rfl) ((mem_cycles_iff ..).mp hc))
  have hH : spans H (univ.erase 0) := by
    refine ⟨conn.1,fun col align => conn.2 col ?_⟩
    intro i _ _ _
    exact align i.succ (mem_erase.mpr ⟨Fin.succ_ne_zero _,mem_univ _⟩) trivial trivial
  obtain ⟨s,hs,t,ht,es,et,eq⟩ := cycle_as_marked_pair H block hit (show (0 : Fin (m+1)) ∉ mC by simp [mC]) hH
  let drop := @removeClosingEdge m
  have path (z) (hz : z ∈ cycles H) (ez : (0 : Fin (m+1)) ∈ z) : drop z ∈ pathSets G u v := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, openPath_of_closed_cycle G u v ne ?_⟩
    rw [close_remove ez]; exact (mem_cycles_iff ..).mp hz
  have diff : drop s ∆ drop t=c := by
    ext a
    have atA := Finset.ext_iff.mp eq a.succ
    simpa [drop,removeClosingEdge,mem_symmDiff,mC] using atA
  have distinct : drop s≠drop t := by
    intro same
    rw [same,symmDiff_self] at diff
    exact ((mem_cycles_iff ..).mp hc).1.1.ne_empty diff.symm
  exact ⟨_,path s hs es,_,path t ht et,distinct,diff⟩

theorem internal_cycles_le_choose (ne : u≠v) (block : isCyclicBlock (addClosingEdge G u v)=true)
    (conn : spans G univ) : (cycles G).card ≤ (pathSets G u v).card.choose 2 := by
  choose a ha b hb ne' eq using fun c : ↥(cycles G) => cycle_as_path_pair G u v ne block conn c.property
  let P := (pathSets G u v).powersetCard 2
  let code (c : ↥(cycles G)) : ↥P := ⟨{a c,b c},mem_powersetCard.mpr
    ⟨insert_subset (ha c) (singleton_subset_iff.mpr (hb c)),card_pair (ne' c)⟩⟩
  have inj : Function.Injective code := by
    intro c d same
    have pair : ({a c,b c} : Finset (Finset (Fin m))) = {a d,b d} := congrArg Subtype.val same
    apply Subtype.ext
    rw [← eq c,← eq d]
    have atA := Finset.ext_iff.mp pair (a c)
    have atB := Finset.ext_iff.mp pair (b c)
    simp only [mem_insert,mem_singleton] at atA atB
    have options : (a c=a d ∧ b c=b d) ∨ (a c=b d ∧ b c=a d) := by
      have ac := atA.mp (Or.inl trivial)
      have bc := atB.mp (Or.inr trivial)
      have diff := ne' c
      grind
    rcases options with h|h
    · rw [h.1,h.2]
    · rw [h.1,h.2,symmDiff_comm]
  simpa only [Fintype.card_coe,P,card_powersetCard] using Fintype.card_le_of_injective code inj

end DistinctCycleLengths.Stations
