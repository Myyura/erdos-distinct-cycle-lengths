module
public import DistinctCycleLengths.V2MaskBands

/-! Recompute the two length numerators by reading the edge bits in
order. This produces the integer pairs used in the moving certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph
open Finset V2XorCatalogue V2K14Fixed

def maskSum (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p::ps, w => (if w.testBit 0 then f p else 0) + maskSum f ps (w >>> 1)

theorem maskSum_eq (f : ℕ × ℕ → ℕ) (ps : List (ℕ × ℕ)) (w : ℕ) :
    maskSum f ps w = ∑ e ∈ decode ps.length w, f ps[e.val] := by
  unfold decode
  rw [sum_filter]
  induction ps generalizing w with
  | nil => simp [maskSum]
  | cons p ps ih =>
    simp only [List.length_cons] at *
    rw [maskSum, Fin.sum_univ_succ, ih]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [Nat.testBit_shiftRight,Nat.add_comm,Fin.val_succ]

def endpointPair (r : AffineRow) (w : ℕ) : ℕ × ℕ :=
  (maskSum Prod.fst r.weights w, maskSum Prod.snd r.weights w)

theorem endpointPair_eq (r : AffineRow) (w : ℕ) : endpointPair r w = endpoints r w := by
  apply Prod.ext <;> exact maskSum_eq _ _ _

theorem count_cycles {r : AffineRow} {a : Spectrum.Verified} (h : Spectrum.aligned r a) :
    (Mesh.cycles r.graph).card = a.data.masks.length := by
  have same : layout a.data.shape.graph = layout r.graph := beq_iff_eq.mp h
  have full := transfer _ _ same _ (a.data.sound a.topology a.words)
  have size : a.data.shape.endpoints.length = r.edges := by
    simpa [layout] using congrArg (fun t => t.2.length) same
  have bounded := a.data.masks_bounded a.topology a.words
  have different : (a.data.masks.map (decode r.edges)).Nodup :=
    List.Nodup.map_on (fun x hx y hy eq =>
      decode_injective_of_lt (size ▸ bounded x hx) (size ▸ bounded y hy) eq) a.distinct
  rw [← full,List.toFinset_card_of_nodup different,List.length_map]

end DistinctCycleLengths.V2MaskGraph
