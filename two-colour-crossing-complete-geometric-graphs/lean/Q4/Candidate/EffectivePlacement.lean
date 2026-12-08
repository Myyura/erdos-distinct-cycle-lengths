import Q4.Candidate.EffectiveInsertion
import Q4.Candidate.ComputedRecipe
import Q4.Candidate.ComputedGeometry
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.GetD
import Mathlib.Data.Sigma.Basic

/-! An explicit catalogue order and the output of the deterministic grid scan
give the same finite-placement interface as the geometric proof. -/
namespace Q4.Candidate.EffectivePlacement
open Q4.Candidate.ConvexSeparation Q4.Candidate.DoubleCapGrid
open Q4.Candidate.UniformInsertion Q4.Candidate.OrientationPreservation
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramCatalog
open Q4.Candidate.ProgramGeometry Q4.Candidate.OriginalVertexLayout
open Q4.Candidate.ProgramField

set_option synthInstance.maxSize 1000 in
def labelEquiv {S : ℕ} (d : Recipe S) (gaps : ℕ) :
    Label d gaps ≃ Fin (Fintype.card (Label d gaps)) := by
  letI : DecidableEq (Label d gaps) := by unfold Label; infer_instance
  exact ((ComputedRecipe.labels_nodup d gaps).getEquivOfForallMemList
    (ComputedRecipe.labels d gaps) (ComputedRecipe.labels_complete d gaps)).symm.trans
      (finCongr (ComputedRecipe.labels_length d gaps))

def prototypeList {α : Type*} [Fintype α] (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) : List Point := List.ofFn (fun i => f (e.symm i))

theorem prototypeList_length {α : Type*} [Fintype α] (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) : (prototypeList f e).length = Fintype.card α :=
  List.length_ofFn

theorem prototypeList_mem {α : Type*} [Fintype α] (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) (r : Point) :
    r ∈ prototypeList f e ↔ ∃a, f a=r := by
  simp only [prototypeList,List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨e.symm i,hi⟩
  · rintro ⟨a,rfl⟩; exact ⟨e a,by simp⟩

theorem prototypeList_toFinset {α : Type*} [Fintype α] (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) :
    (prototypeList f e).toFinset = Finset.univ.image f := by
  ext r
  simp only [List.mem_toFinset,prototypeList_mem,Finset.mem_image,Finset.mem_univ,true_and]

def outputList {α : Type*} [Fintype α] (base : Finset Point) (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) : List Point :=
  (EffectiveInsertion.batch (base.card+Fintype.card α)
    (constructionRadius base (Finset.univ.image f)) base (prototypeList f e)).1.getD []

def points {α : Type*} [Fintype α] (base : Finset Point) (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) (a : α) : Point :=
  (outputList base f e).getD (e a).val (0,0)

theorem outputList_correct {α : Type*} [Fintype α] (base : Finset Point) (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) (hgp : GeneralPosition base)
    (hf : ∀a, phi (f a)<0 ∧ |(f a).2|<2) :
    let ps := outputList base f e
    ps.length = Fintype.card α ∧ ps.Nodup ∧ (∀p∈ps,p∉base) ∧
      GeneralPosition (base ∪ ps.toFinset) ∧
      List.Forall₂ (Placed (base.card+Fintype.card α)
        (constructionRadius base (Finset.univ.image f))) (prototypeList f e) ps := by
  obtain ⟨ps,hrun,hlen,hnd,hout,hgen,hplaced,_⟩ :=
    EffectiveInsertion.common_radius_batch (base.card+Fintype.card α) base (prototypeList f e)
      (by rw [prototypeList_length]) hgp (by
        intro r hr
        obtain ⟨a,rfl⟩ := (prototypeList_mem f e r).mp hr
        exact hf a)
  rw [prototypeList_toFinset] at hrun hplaced
  have houtput : outputList base f e = ps := by simp only [outputList,hrun,Option.getD_some]
  dsimp only
  rw [houtput]
  exact ⟨hlen.trans (prototypeList_length f e),hnd,hout,hgen,hplaced⟩

theorem finite_points_correct {α : Type*} [Fintype α] (base : Finset Point) (f : α → Point)
    (e : α ≃ Fin (Fintype.card α)) (hgp : GeneralPosition base)
    (hf : ∀a, phi (f a)<0 ∧ |(f a).2|<2) :
    Function.Injective (points base f e) ∧ (∀a, points base f e a∉base) ∧
      GeneralPosition (base ∪ Finset.univ.image (points base f e)) ∧
      ∀a, Placed (base.card+Fintype.card α) (constructionRadius base (Finset.univ.image f))
        (f a) (points base f e a) := by
  have spec := outputList_correct base f e hgp hf
  dsimp only at spec
  let ps := outputList base f e
  have hlen : ps.length=Fintype.card α := spec.1
  have hp (a : α) : points base f e a = ps.get ⟨(e a).val,by rw [hlen]; exact (e a).isLt⟩ := by
    change ps.getD (e a).val (0,0) = _
    exact List.getD_eq_get ps (0,0) ⟨(e a).val,by rw [hlen]; exact (e a).isLt⟩
  have hinj : Function.Injective (points base f e) := by
    intro a b hab
    rw [hp,hp] at hab
    have hh := List.nodup_iff_injective_get.mp spec.2.1 hab
    apply e.injective
    exact Fin.ext (congrArg (fun i : Fin ps.length => i.val) hh)
  have himage : Finset.univ.image (points base f e) = ps.toFinset := by
    ext r
    constructor
    · rintro hr
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      rw [hp]
      exact List.mem_toFinset.mpr (List.get_mem _ _)
    · intro hr
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hr)
      refine Finset.mem_image.mpr ⟨e.symm ⟨i.val,by rw [←hlen]; exact i.isLt⟩,Finset.mem_univ _,?_⟩
      rw [hp]
      simpa using hi
  refine ⟨hinj,?_,?_,?_⟩
  · intro a; rw [hp]; exact spec.2.2.1 _ (List.get_mem _ _)
  · rw [himage]; exact spec.2.2.2.1
  · intro a
    have hh := spec.2.2.2.2.get (i:=(e a).val)
      (by rw [prototypeList_length]; exact (e a).isLt)
      (by rw [hlen]; exact (e a).isLt)
    simpa [prototypeList,List.get_ofFn,hp] using hh

/-- The grid-search output, equipped with the geometric interface used by
the existing proof. All proof fields are erased by evaluation. -/
def placement (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) :
    Placement d (ComputedGeometry.geometries n q D W B hW hEven pi) where
  M := (ComputedGeometry.fixedBase n q D W B).card+Fintype.card (Label d (W-1))
  base := ComputedGeometry.fixedBase n q D W B
  prototypes := ComputedGeometry.prototypes n q D W B hW hEven pi d
  points := points (ComputedGeometry.fixedBase n q D W B)
    (prototype d (ComputedGeometry.prototypeTable (ComputedGeometry.geometries n q D W B hW hEven pi)))
    (labelEquiv d (W-1))
  frame_mem := by
    intro k
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨frameParameter B k,
      Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,rfl⟩)
  original_mem := by
    intro j
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ComputedGeometry.parameter n q D W B j,
      Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩)
  prototype_mem := by
    intro l
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
  proto_below := by
    intro r hr
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hr
    exact prototype_below n q D W B hW hEven pi d l
  placed := (finite_points_correct (ComputedGeometry.fixedBase n q D W B)
    (prototype d (ComputedGeometry.prototypeTable (ComputedGeometry.geometries n q D W B hW hEven pi)))
    (labelEquiv d (W-1)) (fixedBase_general_position n q D W B hW)
    (prototype_below n q D W B hW hEven pi d)).2.2.2

theorem placement_correct (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) :
    let p := placement n q D W B hW hEven pi d
    p.base=fixedBase n q D W B ∧
    p.prototypes=ProgramPlacement.prototypes n q D W B hW hEven pi d ∧
    p.M=O n q D W+B+Fintype.card (Label d (W-1)) ∧
    Function.Injective p.points ∧ (∀l,p.points l∉p.base) ∧
    GeneralPosition (p.base ∪ Finset.univ.image p.points) := by
  have h := finite_points_correct (ComputedGeometry.fixedBase n q D W B)
    (prototype d (ComputedGeometry.prototypeTable (ComputedGeometry.geometries n q D W B hW hEven pi)))
    (labelEquiv d (W-1)) (fixedBase_general_position n q D W B hW)
    (prototype_below n q D W B hW hEven pi d)
  refine ⟨rfl,rfl,?_,h.1,h.2.1,h.2.2.1⟩
  change (fixedBase n q D W B).card+_ = _
  rw [fixedBase_card n q D W B hW]

open Q4.Candidate.ProgramPlacement Q4.Candidate.GeometryEncoding
open Q4.Candidate.RationalEncoding Q4.Candidate.MacroLayout

theorem placement_encoded (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) :
    let p := placement n q D W B hW hEven pi d
    ∀z∈p.base ∪ Finset.univ.image p.points,
      BinaryPoint (encodingBudget n q D W B d*(602*(O n q D W+B)+2719)) z := by
  let p := placement n q D W B hW hEven pi d
  obtain ⟨hbase,hproto,hM,_,_,_⟩ := placement_correct n q D W B hW hEven pi d
  have hbcard : p.base.card=O n q D W+B := by rw [hbase,fixedBase_card n q D W B hW]
  let L := encodingBudget n q D W B d
  have hpow : L≤2^L := (Nat.lt_two_pow_self).le
  have hlarge : 10000≤2^L := by dsimp [L,encodingBudget] at hpow ⊢; omega
  have hWH : W≤2^L := by dsimp [L,encodingBudget] at hpow ⊢; omega
  have hBH : B≤2^L := by dsimp [L,encodingBudget] at hpow ⊢; omega
  have hMH : p.M≤2^L := by rw [hM]; dsimp [L,encodingBudget] at hpow ⊢; omega
  have hs : 8*(n*q+1)≤2^L := by dsimp [L,encodingBudget] at hpow ⊢; omega
  have hd : 4*(D+1)≤2^L := by dsimp [L,encodingBudget] at hpow ⊢; omega
  have hA := macros_encoding n q D (2^L) hs hd
  have hbp : ∀z∈p.base, ActualBase (macros n q D) W B z := by
    rw [hbase]; exact fixedBase_provenance n q D W B hW
  have hrp : ∀z∈p.prototypes, ActualPrototype (macros n q D) W B z := by
    rw [hproto]
    intro z hz
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
    exact prototype_provenance n q D W B hW hEven pi d l
  change ∀z∈p.base ∪ Finset.univ.image p.points,
    BinaryPoint (encodingBudget n q D W B d*(602*(O n q D W+B)+2719)) z
  intro z hz
  apply pointBounded_binary z L _
  rcases Finset.mem_union.mp hz with hz|hz
  · have henc := actual_base_encoding (macros n q D) W B (2^L) hlarge hWH hBH hA z (hbp z hz)
    exact point_encoding_mono henc (by omega) (by omega)
  · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
    have henc := actual_placed_encoding (macros n q D) W B p.M (2^L) hlarge hWH hBH hMH hA hW
      p.base p.prototypes hbp hrp _ _ (p.prototype_mem l) (p.placed l)
    rwa [hbcard] at henc

#print axioms prototypeList_toFinset
#print axioms outputList_correct
#print axioms finite_points_correct
#print axioms placement_correct
#print axioms placement_encoded
end Q4.Candidate.EffectivePlacement
