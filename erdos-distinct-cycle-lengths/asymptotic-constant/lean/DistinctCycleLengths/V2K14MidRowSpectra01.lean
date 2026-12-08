module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra01
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def bindings : List (AffineRow × Spectrum.Verified) := []
theorem count : bindings.length = 0 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 0 := by
  norm_num [bindings]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine01.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra01
