module
public import DistinctCycleLengths.V2MaskCircuits
public import DistinctCycleLengths.V2K14FixedSpectrum

/-! A shared certificate for all affine rows having the same labelled
topology. A checked list gives the full measure as an ordinary list sum
with one band for each genuine labelled cycle. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph
open Finset Mesh Mesh.EarCount V2XorCatalogue V2CutCatalogue
open scoped Classical

structure Spectrum where
  shape : Layout
  shores : List ℕ
  generators : List (Fin shape.endpoints.length × ℕ)
  masks : List ℕ

namespace Spectrum

def topologyOK (a : Spectrum) : Bool :=
  let t := tree (m := a.shape.endpoints.length) a.shape.lastVertex
  let shore := sides (m := a.shape.endpoints.length) (n := a.shape.lastVertex+1) a.shores
  decide (isolates a.shape.graph t shore) &&
    a.generators.all (fun p =>
      decide (∀ v, boundary a.shape.graph (decode a.shape.endpoints.length p.2) v = 0) &&
      decide (decode a.shape.endpoints.length p.2 \ t = {p.1}) &&
      decide (p.2 < 2^a.shape.endpoints.length)) &&
    decide (∀ e ∉ t, e ∈ a.generators.map Prod.fst)

def wordsOK (a : Spectrum) : Bool :=
  a.masks == (span a.generators).filter (scopedTest a.generators)

theorem span_bound {m : ℕ} (fs : List (Fin m × ℕ)) (bound : ∀ p ∈ fs, p.2 < 2^m) :
    ∀ w ∈ span fs, w < 2^m := by
  induction fs with
  | nil =>
    intro w hw
    have := List.mem_singleton.mp hw
    subst w
    positivity
  | cons p ps ih =>
    have tail := ih (fun q hq => bound q (List.mem_cons_of_mem _ hq))
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact tail w h
    · rcases List.mem_map.mp h with ⟨v,hv,rfl⟩
      exact Nat.xor_lt_two_pow (tail v hv) (bound _ List.mem_cons_self)

theorem sound (a : Spectrum) (ht : a.topologyOK = true) (hw : a.wordsOK = true) :
    MaskList a.shape.graph a.masks := by
  simp only [topologyOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  rw [show a.masks = _ from beq_iff_eq.mp hw]
  exact scoped_circuits _ _ _ ht.1.1 a.generators
    (fun p hp => (ht.1.2 p hp).1) ht.2
    (span_bound _ fun p hp => (ht.1.2 p hp).2)

theorem masks_bounded (a : Spectrum) (ht : a.topologyOK = true) (hw : a.wordsOK = true) :
    ∀ w ∈ a.masks, w < 2^a.shape.endpoints.length := by
  simp only [topologyOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  rw [show a.masks = _ from beq_iff_eq.mp hw]
  exact fun w h => span_bound _ (fun p hp => (ht.1.2 p hp).2) w (List.mem_filter.mp h).1

structure Verified where
  data : Spectrum
  topology : data.topologyOK = true
  words : data.wordsOK = true
  distinct : data.masks.Nodup

def aligned (r : V2K14Fixed.AffineRow) (a : Verified) : Bool :=
  layout a.data.shape.graph == layout r.graph

noncomputable section
open MeasureTheory MetricFamily V2K14Fixed

theorem band_sum (a : Spectrum) (r : AffineRow)
    (same : layout a.shape.graph = layout r.graph)
    (complete : MaskList a.shape.graph a.masks) (distinct : a.masks.Nodup)
    (bounded : ∀ w ∈ a.masks, w < 2^a.shape.endpoints.length) :
    ∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C) =
      (a.masks.map (fun w => r.band (decode r.edges w))).sum := by
  have full := transfer _ _ same _ complete
  have size : a.shape.endpoints.length = r.edges := by
    simpa [layout] using congrArg (fun t => t.2.length) same
  have nodup : (a.masks.map (decode r.edges)).Nodup := by
    apply List.Nodup.map_on _ distinct
    exact fun x hx y hy eq => decode_injective_of_lt (size ▸ bounded x hx) (size ▸ bounded y hy) eq
  calc
    _ = ∑ C ∈ Mesh.cycles r.graph, r.band C :=
      sum_congr rfl (fun C _ => r.cycle_law C)
    _ = _ := by
      rw [← full, List.sum_toFinset _ nodup]
      simp [Function.comp_def]

theorem checked_band_sum {r : AffineRow} {a : Verified} (h : aligned r a) :
    ∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C) =
      (a.data.masks.map (fun w => r.band (decode r.edges w))).sum :=
  a.data.band_sum r (beq_iff_eq.mp h) (a.data.sound a.topology a.words)
    a.distinct (a.data.masks_bounded a.topology a.words)

end
end Spectrum
end DistinctCycleLengths.V2MaskGraph
