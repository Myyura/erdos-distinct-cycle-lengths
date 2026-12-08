module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2RawBasisSound

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows00

open V2MaskGraph V2K14Fixed

def bindings : List (AffineRow × Spectrum.Verified) := []
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings]
theorem count : bindings.length = 0 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine00.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows00
