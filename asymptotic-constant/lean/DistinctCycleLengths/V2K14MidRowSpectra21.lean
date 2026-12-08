module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra21
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine21.part0[4], shape113), (V2K14MovingAffine21.part0[7], shape111), (V2K14MovingAffine21.part1[2], shape106), (V2K14MovingAffine21.part2[2], shape95), (V2K14MovingAffine21.part2[3], shape101), (V2K14MovingAffine21.part2[7], shape96), (V2K14MovingAffine21.part3[0], shape134), (V2K14MovingAffine21.part3[4], shape99)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1414 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine21.part3[5], shape117), (V2K14MovingAffine21.part3[6], shape26), (V2K14MovingAffine21.part4[0], shape115), (V2K14MovingAffine21.part4[1], shape131), (V2K14MovingAffine21.part4[4], shape81), (V2K14MovingAffine21.part4[6], shape107), (V2K14MovingAffine21.part5[0], shape114), (V2K14MovingAffine21.part5[2], shape132)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1337 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine21.part5[3], shape116), (V2K14MovingAffine21.part5[5], shape80), (V2K14MovingAffine21.part6[1], shape83), (V2K14MovingAffine21.part6[4], shape119), (V2K14MovingAffine21.part7[3], shape133), (V2K14MovingAffine21.part7[5], shape126), (V2K14MovingAffine21.part8[4], shape100), (V2K14MovingAffine21.part8[7], shape118)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1414 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine21.part9[0], shape78), (V2K14MovingAffine21.part9[1], shape82), (V2K14MovingAffine21.part11[0], shape128), (V2K14MovingAffine21.part11[2], shape127), (V2K14MovingAffine21.part11[7], shape127), (V2K14MovingAffine21.part12[0], shape127), (V2K14MovingAffine21.part12[4], shape128), (V2K14MovingAffine21.part12[7], shape127)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1382 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine21.part14[6], shape135), (V2K14MovingAffine21.part14[7], shape24), (V2K14MovingAffine21.part15[2], shape128)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 451 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4
theorem count : bindings.length = 35 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 5998 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine21.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra21
