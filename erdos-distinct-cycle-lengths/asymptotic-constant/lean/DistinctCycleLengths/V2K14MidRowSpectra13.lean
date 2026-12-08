module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra13
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part0[7], shape41), (V2K14MovingAffine13.part1[0], shape41), (V2K14MovingAffine13.part1[1], shape32), (V2K14MovingAffine13.part1[2], shape32), (V2K14MovingAffine13.part1[3], shape32), (V2K14MovingAffine13.part1[7], shape10), (V2K14MovingAffine13.part2[0], shape10), (V2K14MovingAffine13.part2[1], shape10)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1376 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part2[2], shape10), (V2K14MovingAffine13.part3[1], shape10), (V2K14MovingAffine13.part4[0], shape32), (V2K14MovingAffine13.part4[1], shape32), (V2K14MovingAffine13.part4[2], shape32), (V2K14MovingAffine13.part4[3], shape32), (V2K14MovingAffine13.part4[4], shape32), (V2K14MovingAffine13.part4[5], shape10)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1392 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part4[7], shape41), (V2K14MovingAffine13.part5[0], shape41), (V2K14MovingAffine13.part5[3], shape24), (V2K14MovingAffine13.part5[4], shape127), (V2K14MovingAffine13.part5[5], shape127), (V2K14MovingAffine13.part5[6], shape127), (V2K14MovingAffine13.part7[6], shape135), (V2K14MovingAffine13.part7[7], shape110)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1365 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part8[0], shape32), (V2K14MovingAffine13.part8[5], shape110), (V2K14MovingAffine13.part9[3], shape24), (V2K14MovingAffine13.part10[0], shape92), (V2K14MovingAffine13.part10[1], shape48), (V2K14MovingAffine13.part10[2], shape105), (V2K14MovingAffine13.part10[5], shape8), (V2K14MovingAffine13.part10[6], shape6)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1237 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part10[7], shape135), (V2K14MovingAffine13.part11[3], shape32), (V2K14MovingAffine13.part11[4], shape32), (V2K14MovingAffine13.part11[5], shape32), (V2K14MovingAffine13.part11[6], shape10), (V2K14MovingAffine13.part11[7], shape57), (V2K14MovingAffine13.part12[0], shape57), (V2K14MovingAffine13.part12[1], shape57)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 1549 := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part12[2], shape57), (V2K14MovingAffine13.part12[3], shape32), (V2K14MovingAffine13.part12[4], shape32), (V2K14MovingAffine13.part12[5], shape74), (V2K14MovingAffine13.part12[6], shape51), (V2K14MovingAffine13.part12[7], shape41), (V2K14MovingAffine13.part13[0], shape41), (V2K14MovingAffine13.part13[1], shape24)]
theorem part5OK : part5.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part5Size : (part5.map (fun p => p.2.data.masks.length)).sum = 1550 := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part13[2], shape24), (V2K14MovingAffine13.part13[3], shape24), (V2K14MovingAffine13.part13[4], shape24), (V2K14MovingAffine13.part13[5], shape127), (V2K14MovingAffine13.part13[6], shape127), (V2K14MovingAffine13.part13[7], shape127), (V2K14MovingAffine13.part14[0], shape127), (V2K14MovingAffine13.part14[1], shape127)]
theorem part6OK : part6.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part6Size : (part6.map (fun p => p.2.data.masks.length)).sum = 1140 := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part14[2], shape127), (V2K14MovingAffine13.part14[3], shape127), (V2K14MovingAffine13.part14[4], shape127), (V2K14MovingAffine13.part14[5], shape127), (V2K14MovingAffine13.part14[6], shape127), (V2K14MovingAffine13.part14[7], shape127), (V2K14MovingAffine13.part15[0], shape127), (V2K14MovingAffine13.part15[1], shape127)]
theorem part7OK : part7.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part7Size : (part7.map (fun p => p.2.data.masks.length)).sum = 1368 := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine13.part15[2], shape127), (V2K14MovingAffine13.part15[3], shape127), (V2K14MovingAffine13.part15[4], shape127), (V2K14MovingAffine13.part15[5], shape127), (V2K14MovingAffine13.part15[6], shape127), (V2K14MovingAffine13.part15[7], shape24)]
theorem part8OK : part8.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part8Size : (part8.map (fun p => p.2.data.masks.length)).sum = 950 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem count : bindings.length = 70 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK,part5OK,part6OK,part7OK,part8OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 11927 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size,part5Size,part6Size,part7Size,part8Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine13.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra13
