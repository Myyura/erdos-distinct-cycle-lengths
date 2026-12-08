module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra17
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part0[0], shape110), (V2K14MovingAffine17.part0[1], shape13), (V2K14MovingAffine17.part0[2], shape13), (V2K14MovingAffine17.part0[3], shape13), (V2K14MovingAffine17.part0[4], shape39), (V2K14MovingAffine17.part0[5], shape77), (V2K14MovingAffine17.part0[6], shape77), (V2K14MovingAffine17.part1[1], shape127)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1276 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part1[2], shape127), (V2K14MovingAffine17.part1[3], shape127), (V2K14MovingAffine17.part1[4], shape127), (V2K14MovingAffine17.part1[5], shape135), (V2K14MovingAffine17.part1[6], shape135), (V2K14MovingAffine17.part1[7], shape135), (V2K14MovingAffine17.part2[0], shape32), (V2K14MovingAffine17.part2[1], shape24)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1379 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part2[2], shape24), (V2K14MovingAffine17.part3[0], shape127), (V2K14MovingAffine17.part3[1], shape135), (V2K14MovingAffine17.part3[3], shape71), (V2K14MovingAffine17.part3[5], shape135), (V2K14MovingAffine17.part3[6], shape41), (V2K14MovingAffine17.part3[7], shape41), (V2K14MovingAffine17.part4[0], shape32)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1468 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part4[2], shape32), (V2K14MovingAffine17.part4[3], shape32), (V2K14MovingAffine17.part4[7], shape10), (V2K14MovingAffine17.part5[1], shape32), (V2K14MovingAffine17.part5[2], shape32), (V2K14MovingAffine17.part5[3], shape32), (V2K14MovingAffine17.part5[4], shape135), (V2K14MovingAffine17.part6[2], shape110)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1521 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part6[3], shape127), (V2K14MovingAffine17.part6[4], shape127), (V2K14MovingAffine17.part6[5], shape127), (V2K14MovingAffine17.part6[6], shape127), (V2K14MovingAffine17.part6[7], shape32), (V2K14MovingAffine17.part7[0], shape1), (V2K14MovingAffine17.part7[2], shape127), (V2K14MovingAffine17.part7[3], shape127)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 1348 := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part7[5], shape0), (V2K14MovingAffine17.part7[6], shape0), (V2K14MovingAffine17.part7[7], shape135), (V2K14MovingAffine17.part8[0], shape54), (V2K14MovingAffine17.part8[1], shape41), (V2K14MovingAffine17.part8[3], shape0), (V2K14MovingAffine17.part9[0], shape135), (V2K14MovingAffine17.part9[2], shape93)]
theorem part5OK : part5.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part5Size : (part5.map (fun p => p.2.data.masks.length)).sum = 1313 := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part9[3], shape110), (V2K14MovingAffine17.part9[4], shape110), (V2K14MovingAffine17.part10[1], shape10), (V2K14MovingAffine17.part10[2], shape0), (V2K14MovingAffine17.part10[3], shape0), (V2K14MovingAffine17.part10[4], shape135), (V2K14MovingAffine17.part10[5], shape32), (V2K14MovingAffine17.part10[6], shape24)]
theorem part6OK : part6.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part6Size : (part6.map (fun p => p.2.data.masks.length)).sum = 1143 := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part10[7], shape24), (V2K14MovingAffine17.part11[1], shape135), (V2K14MovingAffine17.part11[2], shape24), (V2K14MovingAffine17.part11[5], shape105), (V2K14MovingAffine17.part11[7], shape127), (V2K14MovingAffine17.part12[0], shape127), (V2K14MovingAffine17.part12[1], shape127), (V2K14MovingAffine17.part14[4], shape67)]
theorem part7OK : part7.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part7Size : (part7.map (fun p => p.2.data.masks.length)).sum = 1275 := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine17.part14[7], shape88), (V2K14MovingAffine17.part15[1], shape17), (V2K14MovingAffine17.part15[2], shape128)]
theorem part8OK : part8.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part8Size : (part8.map (fun p => p.2.data.masks.length)).sum = 483 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem count : bindings.length = 67 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK,part5OK,part6OK,part7OK,part8OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 11206 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size,part5Size,part6Size,part7Size,part8Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine17.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra17
