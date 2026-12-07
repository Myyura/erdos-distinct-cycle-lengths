module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2K14ShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra24
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine24.part0[0], shape74), (V2K14MovingAffine24.part0[1], shape21), (V2K14MovingAffine24.part0[2], shape28), (V2K14MovingAffine24.part0[3], shape37), (V2K14MovingAffine24.part0[4], shape28), (V2K14MovingAffine24.part0[5], shape37), (V2K14MovingAffine24.part0[6], shape28), (V2K14MovingAffine24.part0[7], shape38)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 120 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine24.part1[0], shape36), (V2K14MovingAffine24.part1[1], shape34), (V2K14MovingAffine24.part4[0], shape109)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 71 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1
theorem count : bindings.length = 11 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 191 := by
  norm_num [bindings,part0Size,part1Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine24.rows.filter (fun r => r.edges ≤ 15)).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra24
