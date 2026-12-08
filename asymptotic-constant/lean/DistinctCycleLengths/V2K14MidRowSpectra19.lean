module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra19
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine19.part0[0], shape128), (V2K14MovingAffine19.part0[3], shape136), (V2K14MovingAffine19.part2[7], shape2), (V2K14MovingAffine19.part3[0], shape2), (V2K14MovingAffine19.part3[1], shape105), (V2K14MovingAffine19.part3[2], shape105), (V2K14MovingAffine19.part3[3], shape39), (V2K14MovingAffine19.part3[4], shape10)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1248 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine19.part3[5], shape10), (V2K14MovingAffine19.part3[6], shape61), (V2K14MovingAffine19.part4[1], shape39), (V2K14MovingAffine19.part4[2], shape39), (V2K14MovingAffine19.part4[3], shape39), (V2K14MovingAffine19.part4[4], shape39), (V2K14MovingAffine19.part4[5], shape105), (V2K14MovingAffine19.part4[6], shape105)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1502 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine19.part4[7], shape39), (V2K14MovingAffine19.part5[0], shape41), (V2K14MovingAffine19.part5[1], shape10), (V2K14MovingAffine19.part5[2], shape105), (V2K14MovingAffine19.part5[3], shape32), (V2K14MovingAffine19.part5[4], shape39), (V2K14MovingAffine19.part5[5], shape39), (V2K14MovingAffine19.part5[6], shape21)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1436 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine19.part5[7], shape21), (V2K14MovingAffine19.part6[0], shape61), (V2K14MovingAffine19.part6[1], shape61), (V2K14MovingAffine19.part6[2], shape12), (V2K14MovingAffine19.part6[3], shape57), (V2K14MovingAffine19.part6[4], shape105), (V2K14MovingAffine19.part6[5], shape130), (V2K14MovingAffine19.part6[6], shape130)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1356 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine19.part6[7], shape112), (V2K14MovingAffine19.part9[3], shape9), (V2K14MovingAffine19.part9[4], shape105), (V2K14MovingAffine19.part9[5], shape14), (V2K14MovingAffine19.part9[6], shape62), (V2K14MovingAffine19.part9[7], shape62), (V2K14MovingAffine19.part10[1], shape28), (V2K14MovingAffine19.part10[2], shape25)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 1289 := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine19.part10[3], shape29), (V2K14MovingAffine19.part10[4], shape108), (V2K14MovingAffine19.part10[5], shape47), (V2K14MovingAffine19.part10[6], shape33), (V2K14MovingAffine19.part13[2], shape33), (V2K14MovingAffine19.part14[0], shape63), (V2K14MovingAffine19.part14[6], shape90), (V2K14MovingAffine19.part14[7], shape108)]
theorem part5OK : part5.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part5Size : (part5.map (fun p => p.2.data.masks.length)).sum = 1604 := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine19.part15[2], shape24), (V2K14MovingAffine19.part15[4], shape32), (V2K14MovingAffine19.part15[6], shape128), (V2K14MovingAffine19.part15[7], shape61)]
theorem part6OK : part6.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part6Size : (part6.map (fun p => p.2.data.masks.length)).sum = 685 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6
theorem count : bindings.length = 52 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK,part5OK,part6OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 9120 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size,part5Size,part6Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine19.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra19
