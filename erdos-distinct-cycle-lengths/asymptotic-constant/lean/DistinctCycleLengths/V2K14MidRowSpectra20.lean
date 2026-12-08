module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra20
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine20.part0[0], shape61), (V2K14MovingAffine20.part0[1], shape81), (V2K14MovingAffine20.part0[2], shape81), (V2K14MovingAffine20.part0[4], shape81), (V2K14MovingAffine20.part0[5], shape81), (V2K14MovingAffine20.part0[7], shape128), (V2K14MovingAffine20.part1[0], shape128), (V2K14MovingAffine20.part3[2], shape128)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1433 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine20.part3[3], shape10), (V2K14MovingAffine20.part6[0], shape105), (V2K14MovingAffine20.part6[1], shape105), (V2K14MovingAffine20.part6[2], shape10), (V2K14MovingAffine20.part6[3], shape24), (V2K14MovingAffine20.part6[4], shape105), (V2K14MovingAffine20.part6[5], shape105), (V2K14MovingAffine20.part8[4], shape57)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1234 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine20.part9[5], shape52), (V2K14MovingAffine20.part10[0], shape69), (V2K14MovingAffine20.part10[1], shape23), (V2K14MovingAffine20.part10[2], shape23), (V2K14MovingAffine20.part13[1], shape104), (V2K14MovingAffine20.part13[2], shape104), (V2K14MovingAffine20.part13[3], shape104)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1169 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2
theorem count : bindings.length = 23 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 3836 := by
  norm_num [bindings,part0Size,part1Size,part2Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine20.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra20
