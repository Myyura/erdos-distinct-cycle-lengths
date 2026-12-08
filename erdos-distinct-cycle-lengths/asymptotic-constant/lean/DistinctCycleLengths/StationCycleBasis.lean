module
public import DistinctCycleLengths.MeshRootedCycle
public import DistinctCycleLengths.MetricSpanningTrees
public import DistinctCycleLengths.MeshZeroForest

/-! Given a cycle avoiding a mark, take a forest basis in which this cycle
is fundamental and the mark is another chord. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.EarCount Mesh.Subdivision MetricTrees
open scoped Classical symmDiff
variable {m n : ℕ} (G : Edges m n)

theorem extend_forest {A F : Finset (Fin m)} (ha : spans G A) (sub : F ⊆ A) (free : Independent G F) :
    ∃ T ∈ trees G, F ⊆ T ∧ T ⊆ A := by
  let good := A.powerset.filter (fun T => spans G T ∧ F ⊆ T)
  have hh : A ∈ good := by simp [good,ha,sub]
  obtain ⟨T,hT,minimal⟩ := exists_min_image good card ⟨A,hh⟩
  obtain ⟨st,conn,keep⟩ := mem_filter.mp hT
  have inA := mem_powerset.mp st
  have ind : Independent G T := by
    intro s hs ev
    by_contra! ne
    obtain ⟨c,hc,cs⟩ := even_contains_cycle G ev ne
    have cc := cycle_minimal ((mem_cycles_iff ..).mp hc)
    have miss : ¬c ⊆ F := fun cf => cc.1.ne_empty (free c cf cc.2.1)
    obtain ⟨e,he,off⟩ := not_subset.mp miss
    have newconn := erase_cycle_spans G conn hc (cs.trans hs) he
    have kept : F ⊆ T.erase e := by
      intro a hf
      exact mem_erase.mpr ⟨fun eq => off (eq ▸ hf),keep hf⟩
    have bound := minimal (T.erase e) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans inA),newconn,kept⟩)
    exact (card_erase_lt_of_mem (hs (cs he))).not_ge bound
  obtain ⟨v,_⟩ := conn.1
  have size := independent_card (G:=G) (U:=univ) (subset_univ _) (mem_univ v) ind
  simp only [card_univ,Fintype.card_fin] at size
  have pos := v.isLt
  exact ⟨T,(mem_trees G).mpr ⟨conn,by have := spans_size G conn; omega⟩,keep,inA⟩

theorem fundamental_avoiding {c : Finset (Fin m)} (hc : c ∈ cycles G) {e : Fin m} (off : e ∉ c)
    (conn : spans G (univ.erase e)) :
    ∃ b : ForestBasis G, ∃ i j : Chord b, i.val=e ∧ i≠j ∧ b.fund j=c := by
  obtain ⟨x,hx⟩ := ((mem_cycles_iff ..).mp hc).1.1
  have cc := cycle_minimal ((mem_cycles_iff ..).mp hc)
  have free : Independent G (c.erase x) := by
    intro s hs ev
    apply (cc.2.2 s (hs.trans (erase_subset ..)) ev).resolve_right
    rintro rfl
    exact (notMem_erase x s) (hs hx)
  have sub : c.erase x ⊆ univ.erase e := fun a ha => mem_erase.mpr
    ⟨fun eq => off (eq ▸ mem_of_mem_erase ha),mem_univ _⟩
  obtain ⟨T,hT,keep,rest⟩ := extend_forest G conn sub free
  have both := (mem_trees G).mp hT
  obtain ⟨v,_⟩ := conn.1
  have maxSize (s) (ind : Independent G s) : s.card ≤ T.card := by
    have h := independent_card (G:=G) (U:=univ) (subset_univ _) (mem_univ v) ind
    simp only [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨b,tree⟩ := basis_of_maximum G T (tree_independent G hT) maxSize
  have xe : x ≠ e := fun eq => off (eq ▸ hx)
  have xout : x ∉ b.forest := by
    rw [tree]
    intro inside
    exact no_tree_cycle G hT hc (fun a ha => by
      rcases eq_or_ne a x with rfl|ne
      · exact inside
      · exact keep (mem_erase.mpr ⟨ne,ha⟩))
  let j : Chord b := ⟨x,xout⟩
  let i : Chord b := ⟨e,by rw [tree]; exact fun h => (notMem_erase e univ) (rest h)⟩
  refine ⟨b,i,j,rfl,(fun eq => xe (congrArg Subtype.val eq).symm),?_⟩
  apply equal_outside_forest b.independent (b.even j) cc.2.1
  rw [b.chord]
  ext a
  simp only [mem_singleton,mem_sdiff]
  constructor
  · rintro rfl
    exact ⟨hx,xout⟩
  · rintro ⟨ha,miss⟩
    by_contra ne
    exact miss (tree.symm ▸ keep (mem_erase.mpr ⟨ne,ha⟩))

end DistinctCycleLengths.Stations
