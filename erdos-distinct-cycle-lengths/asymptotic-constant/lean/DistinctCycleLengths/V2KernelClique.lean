module
public import DistinctCycleLengths.V2KernelTriangleFamily
public import DistinctCycleLengths.RigidCycleTransport

/-! A direct source on the unbounded family of complete graphs. Each
three-vertex subset supplies its genuine three-edge triangle. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Clique
open Finset Mesh Mesh.EarCount Mesh.Subdivision RigidApex SimpleGraph TwoTrees
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev K (V : Type) := (⊤ : SimpleGraph V)
def sets (V : Type) [Fintype V] := (univ : Finset V).powersetCard 3
def inside (T : Finset V) := univ.map (sideLabel (K V) T)
def pair (e : (K V).edgeSet) : Finset V := {(ends _ e).1,(ends _ e).2}

omit [Fintype V] [DecidableEq V] in
theorem endpoints (e : (K V).edgeSet) : (ends _ e).1 ≠ (ends _ e).2 :=
  ThreeCut.ends_adj (K V) e

omit [Fintype V] in
theorem mem_inside (T : Finset V) (e : (K V).edgeSet) : e∈inside T ↔ pair e ⊆ T := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    have eq := (sideLabel (K V) T a).val.out_eq
    exact insert_subset ((side_vertices (K V) T a) (eq ▸ Sym2.mem_mk_left ..))
      (singleton_subset_iff.mpr (side_vertices (K V) T a (eq ▸ Sym2.mem_mk_right ..)))
  · intro h
    let x : ↥T := ⟨(ends _ e).1,h (mem_insert_self ..)⟩
    let y : ↥T := ⟨(ends _ e).2,h (mem_insert_of_mem (mem_singleton_self _))⟩
    let a : (sideGraph (K V) T).edgeSet := ⟨s(x,y),endpoints e⟩
    exact mem_map.mpr ⟨a,mem_univ _,Subtype.ext e.val.out_eq⟩

def shoreIso (T : Finset V) : sideGraph (K V) T ≃g K ↥T where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro a b; exact not_congr Subtype.coe_inj.symm

omit [Fintype V] in
theorem inside_size (T : Finset V) (sz : T.card=3) : (inside T).card=3 := by
  simp only [inside,card_map,card_univ]
  rw [Fintype.card_congr (shoreIso T).mapEdgeSet,←edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,Fintype.card_coe,sz]
  decide

private theorem triangle_on_three {W : Type} [Fintype W] [DecidableEq W] (size : Fintype.card W=3) :
    Circuit (ends (K W)) univ := by
  have valid : Circuit triangle univ := by
    apply (abstract_circuit_iff ..).mpr; apply (mem_cycles_iff ..).mp; decide
  obtain ⟨tri⟩ := simple_relabelling (g:=triangle) (by decide) (by decide)
  let vert := (Fintype.equivFinOfCardEq size).symm
  have conn : ∀ i j : Fin 3,i≠j → (underlying triangle).Adj i j := by
    intro i j ne
    refine ⟨ne,?_⟩
    unfold SameEnds
    revert ne j i
    decide
  let iso : underlying triangle ≃g K W := {
    toEquiv := vert
    map_rel_iff' := by
      intro a b
      exact ⟨fun h => conn _ _ (fun e => h (congrArg vert e)),fun h => vert.injective.ne h.1⟩ }
  have first := tri.circuit univ valid
  have second := (graphRelabelling iso).circuit _ first
  simpa using second

theorem inside_valid (T : Finset V) (sz : T.card=3) : Circuit (ends (K V)) (inside T) := by
  have child : Circuit (ends (sideGraph (K V) T)) univ := by
    have h := (graphRelabelling (shoreIso T).symm).circuit univ (triangle_on_three (by simpa using sz))
    simpa using h
  apply (abstract_circuit_iff ..).mpr
  apply cycle_embedding _ _ _ (Function.Embedding.subtype (· ∈ T)) _ ((abstract_circuit_iff ..).mp child)
  intro e
  exact Sym2.mk_eq_mk_iff.mp ((congrArg (Sym2.map (Subtype.val : ↥T → V)) e.val.out_eq).trans
    (sideLabel (K V) T e).val.out_eq.symm)

omit [Fintype V] in
private theorem vertices_recover {T U : Finset V} (size : T.card=3) (eq : inside T = inside U) : T⊆U := by
  intro x hx
  obtain ⟨y,hy,away⟩ := exists_mem_notMem_of_card_lt_card (s:={x}) (t:=T) (by simp [size])
  have ne : x≠y := fun h => away (mem_singleton.mpr h.symm)
  let e : (K V).edgeSet := ⟨s(x,y),ne⟩
  have endpoints : pair e={x,y} := by
    have same := Sym2.eq_iff.mp e.val.out_eq
    rcases same with ⟨a,b⟩|⟨a,b⟩ <;> change {(ends _ e).1,(ends _ e).2}=_ <;>
      change e.val.out.1=_ at a <;> change e.val.out.2=_ at b <;> simp [ends,a,b,pair_comm]
  have member := (mem_inside T e).mpr (endpoints ▸ insert_subset hx (singleton_subset_iff.mpr hy))
  have sub := (mem_inside U e).mp (eq ▸ member)
  exact sub (endpoints ▸ mem_insert_self ..)

theorem complete_payment (large : 66≤Fintype.card V) : Coverage (ends (K V)) stateMass kernelPaying := by
  let I := ↥(sets V)
  have sz (i : I) : i.val.card=3 := (mem_powersetCard.mp i.property).2
  apply uniform_triangles (ends (K V)) (fun i : I => inside i.val) (fun i => inside_valid _ (sz i))
    (fun i j eq => Subtype.ext (subset_antisymm (vertices_recover (sz i) eq) (vertices_recover (sz j) eq.symm)))
    (fun i => inside_size _ (sz i)) (by omega) (Fintype.card V-2) (by omega)
  intro e
  have c := card_filter_powersetCard_subset (pair e) (univ : Finset V) 3 (subset_univ _)
    (show (pair e).card≤3 by rw [pair,card_pair (endpoints e)]; decide)
  rw [card_univ,pair,card_pair (endpoints e),show 3-2=1 by decide,Nat.choose_one_right] at c
  apply Eq.trans _ c
  apply card_bij (fun i _ => i.val)
  · intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi
    exact mem_filter.mpr ⟨i.property,(mem_inside i.val e).mp hi⟩
  · intro i _ j _ eq
    exact Subtype.ext eq
  · intro T h
    obtain ⟨member,kept⟩ := mem_filter.mp h
    refine ⟨⟨T,member⟩,?_,rfl⟩
    simp only [mem_filter,mem_univ,true_and]
    exact (mem_inside T e).mpr kept

end
end DistinctCycleLengths.V2.TwoState.Hull.Clique
