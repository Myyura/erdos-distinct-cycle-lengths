module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra22
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine22.part0[0], shape110), (V2K14MovingAffine22.part0[2], shape91), (V2K14MovingAffine22.part1[0], shape127), (V2K14MovingAffine22.part1[2], shape127), (V2K14MovingAffine22.part1[4], shape135), (V2K14MovingAffine22.part2[0], shape127), (V2K14MovingAffine22.part2[3], shape110), (V2K14MovingAffine22.part2[6], shape127)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1370 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine22.part3[0], shape137), (V2K14MovingAffine22.part3[2], shape124), (V2K14MovingAffine22.part3[6], shape135), (V2K14MovingAffine22.part4[0], shape127), (V2K14MovingAffine22.part5[1], shape57), (V2K14MovingAffine22.part5[3], shape89), (V2K14MovingAffine22.part5[4], shape135), (V2K14MovingAffine22.part6[2], shape57)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1513 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine22.part6[5], shape107), (V2K14MovingAffine22.part7[0], shape24), (V2K14MovingAffine22.part7[1], shape120), (V2K14MovingAffine22.part7[7], shape102), (V2K14MovingAffine22.part8[0], shape41), (V2K14MovingAffine22.part8[1], shape105), (V2K14MovingAffine22.part8[3], shape87), (V2K14MovingAffine22.part9[0], shape135)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1415 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine22.part9[7], shape52), (V2K14MovingAffine22.part10[2], shape70), (V2K14MovingAffine22.part10[4], shape32), (V2K14MovingAffine22.part10[5], shape24), (V2K14MovingAffine22.part11[5], shape110), (V2K14MovingAffine22.part11[6], shape66), (V2K14MovingAffine22.part12[0], shape109), (V2K14MovingAffine22.part12[5], shape129)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1414 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine22.part14[1], shape97), (V2K14MovingAffine22.part14[2], shape110), (V2K14MovingAffine22.part14[4], shape84), (V2K14MovingAffine22.part15[0], shape98), (V2K14MovingAffine22.part15[2], shape86), (V2K14MovingAffine22.part15[3], shape6), (V2K14MovingAffine22.part15[4], shape127)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 1208 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4
theorem count : bindings.length = 39 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 6920 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine22.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra22
