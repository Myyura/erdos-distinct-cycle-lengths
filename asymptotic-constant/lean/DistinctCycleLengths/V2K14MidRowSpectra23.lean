module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra23
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part0[0], shape128), (V2K14MovingAffine23.part0[1], shape4), (V2K14MovingAffine23.part0[3], shape85), (V2K14MovingAffine23.part1[0], shape127), (V2K14MovingAffine23.part1[2], shape75), (V2K14MovingAffine23.part1[3], shape34), (V2K14MovingAffine23.part1[5], shape105), (V2K14MovingAffine23.part2[1], shape135)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1423 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part2[7], shape21), (V2K14MovingAffine23.part3[1], shape41), (V2K14MovingAffine23.part3[3], shape32), (V2K14MovingAffine23.part3[6], shape135), (V2K14MovingAffine23.part4[1], shape94), (V2K14MovingAffine23.part4[2], shape92), (V2K14MovingAffine23.part4[4], shape79), (V2K14MovingAffine23.part4[7], shape61)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1432 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part5[3], shape76), (V2K14MovingAffine23.part5[6], shape118), (V2K14MovingAffine23.part5[7], shape87), (V2K14MovingAffine23.part6[1], shape135), (V2K14MovingAffine23.part6[2], shape135), (V2K14MovingAffine23.part6[4], shape0), (V2K14MovingAffine23.part7[6], shape21), (V2K14MovingAffine23.part8[2], shape10)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1277 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part8[4], shape81), (V2K14MovingAffine23.part8[6], shape15), (V2K14MovingAffine23.part8[7], shape77), (V2K14MovingAffine23.part9[4], shape10), (V2K14MovingAffine23.part9[6], shape18), (V2K14MovingAffine23.part9[7], shape44), (V2K14MovingAffine23.part10[1], shape61), (V2K14MovingAffine23.part10[3], shape10)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1234 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part10[6], shape121), (V2K14MovingAffine23.part10[7], shape62)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 386 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4
theorem count : bindings.length = 34 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 5752 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine23.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra23
