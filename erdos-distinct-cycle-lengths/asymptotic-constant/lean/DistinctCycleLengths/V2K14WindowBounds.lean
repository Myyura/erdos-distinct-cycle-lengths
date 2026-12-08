module
public import DistinctCycleLengths.V2K14FixedRow

/-! Two computable sufficient bounds for an affine endpoint spectrum. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Window
open V2K14Fixed

def endpointOK (r : AffineRow) (f : ℕ × ℕ → ℕ) : Bool :=
  let w := r.weights.map f
  320*w.sum ≤ 15365*r.edgeDen ||
    w.all (fun x => x ≤ 15365*r.edgeDen/(320*r.vertices))

def rowOK (r : AffineRow) : Bool := endpointOK r Prod.fst && endpointOK r Prod.snd

end DistinctCycleLengths.V2K14.Window
