module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2K14ShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra13
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part0[0], shape105), (V2K14MovingAffine13.part0[1], shape119), (V2K14MovingAffine13.part0[2], shape2), (V2K14MovingAffine13.part0[3], shape69), (V2K14MovingAffine13.part0[4], shape105), (V2K14MovingAffine13.part0[5], shape0), (V2K14MovingAffine13.part0[6], shape115)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 204 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0
theorem count : bindings.length = 7 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 204 := by
  norm_num [bindings,part0Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine13.rows.filter (fun r => r.edges ≤ 15)).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra13
