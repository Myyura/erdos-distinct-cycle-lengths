module
public import DistinctCycleLengths.RigidPairSeed

/-! Counting actual host cycles inside a BG subdivision. A core circuit
lifts injectively and contains precisely the segments of its chosen links. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel
open SimpleGraph Finset Mesh.Subdivision TwoTrees
open scoped Classical
variable {F : Skeleton} (M : LinkModel F)

def drawnPairs (e f : F.Edge) : Finset (Finset F.Edge) :=
  (cyclePairs (ends F.graph) e f).filter (fun c => ∀ z∈c,z∈Set.range M.edge)

def drawn (s : Finset M.links) := (lift M.inner s).map M.edge

theorem drawn_injective : Function.Injective M.drawn := by
  intro s t eq
  have same := Finset.map_injective M.edge eq
  exact (project_lift M.inner s).symm.trans ((congrArg (project M.inner) same).trans (project_lift M.inner t))

theorem drawn_segment (s : Finset M.links) (t : Seg M.inner) : M.edge t∈M.drawn s ↔ t.1∈s := by
  simp [drawn]

theorem drawn_cycle {s : Finset M.links} (hc : Cycle M.graph s) : Cycle (ends F.graph) (M.drawn s) := by
  apply cycle_embedding _ _ M.edge M.vertex _ ((cycle_lift_iff M.graph M.inner s).mpr hc)
  intro t
  exact Sym2.mk_eq_mk_iff.mp ((M.incidence t).trans (M.edge t).val.out_eq.symm)

theorem draw_pair {s : Finset M.links} (hc : Cycle M.graph s) (p q : Seg M.inner)
    (hp : p.1∈s) (hq : q.1∈s) : M.drawn s∈M.drawnPairs (M.edge p) (M.edge q) := by
  simp only [drawnPairs,cyclePairs,mem_filter,mem_univ,true_and]
  refine ⟨⟨M.drawn_cycle hc,(M.drawn_segment s p).mpr hp,(M.drawn_segment s q).mpr hq⟩,?_⟩
  intro z hz;obtain ⟨t,_,eq⟩ := mem_map.mp hz;exact ⟨t,eq⟩

theorem drawn_pairs_mono (N : LinkModel F) (sub : Set.range M.edge⊆Set.range N.edge) (e f : F.Edge) :
    M.drawnPairs e f⊆N.drawnPairs e f := by
  intro c hc
  obtain ⟨cyc,cover⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨cyc,fun z hz => sub (cover z hz)⟩

theorem draw_count (p q : Seg M.inner) :
    (cyclePairs M.graph p.1 q.1).card ≤ (M.drawnPairs (M.edge p) (M.edge q)).card := by
  let A := cyclePairs M.graph p.1 q.1
  have inside : A.image M.drawn ⊆ M.drawnPairs (M.edge p) (M.edge q) := by
    rintro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨hc,hp,hq⟩ := (mem_filter.mp hs).2
    exact M.draw_pair hc p q hp hq
  have h := card_le_card inside;rw [card_image_of_injective _ M.drawn_injective] at h;exact h

def excess : ℤ := (Fintype.card M.links:ℤ)-Fintype.card M.verts

theorem Ear.excess {M : LinkModel F} (E : M.Ear) : E.extended.excess=M.excess+1 := by
  change (Fintype.card (Option (M.links ⊕ E.pins.Pos)):ℤ)-Fintype.card (M.verts ⊕ E.pins.Pos)=_
  simp only [Fintype.card_option,Fintype.card_sum,LinkModel.excess,Nat.cast_add,Nat.cast_one]
  omega

theorem excess_full (full : Function.Surjective M.edge) : M.excess=(F.graph.edgeFinset.card:ℤ)-F.n := by
  let Ed := Equiv.ofBijective M.edge ⟨M.edge.injective,full⟩
  let Vt := Equiv.ofBijective M.vertex ⟨M.vertex.injective,M.full_vertices full⟩
  have eqE := Fintype.card_congr Ed
  have eqV := Fintype.card_congr Vt
  have zero := M.full_short full
  change Fintype.card ((i : M.links) × Fin (M.inner i+1))=Fintype.card F.Edge at eqE
  change Fintype.card (M.verts ⊕ ((i : M.links) × Fin (M.inner i)))=Fintype.card (Fin F.n) at eqV
  simp only [Fintype.card_sigma,Fintype.card_fin,zero,zero_add,sum_const_zero,Finset.sum_const,nsmul_eq_mul,
    mul_one,card_univ,Fintype.card_sum,add_zero,← SimpleGraph.edgeFinset_card] at eqE eqV
  have ord : Fintype.card M.links=F.graph.edgeFinset.card := by exact_mod_cast eqE
  simp only [LinkModel.excess,ord,eqV]

end DistinctCycleLengths.RigidApex.LinkModel
