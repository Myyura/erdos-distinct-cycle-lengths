module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra18
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine18.part0[4], shape128), (V2K14MovingAffine18.part0[5], shape128), (V2K14MovingAffine18.part1[1], shape38), (V2K14MovingAffine18.part1[2], shape43), (V2K14MovingAffine18.part1[4], shape65), (V2K14MovingAffine18.part2[0], shape55), (V2K14MovingAffine18.part2[3], shape128), (V2K14MovingAffine18.part3[2], shape64)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 1544 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine18.part3[4], shape37), (V2K14MovingAffine18.part3[5], shape43), (V2K14MovingAffine18.part4[1], shape128), (V2K14MovingAffine18.part4[4], shape59), (V2K14MovingAffine18.part5[3], shape36), (V2K14MovingAffine18.part5[4], shape103), (V2K14MovingAffine18.part5[7], shape7), (V2K14MovingAffine18.part6[0], shape53)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1493 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine18.part6[3], shape128), (V2K14MovingAffine18.part6[4], shape40), (V2K14MovingAffine18.part6[5], shape11), (V2K14MovingAffine18.part6[7], shape125), (V2K14MovingAffine18.part7[1], shape123), (V2K14MovingAffine18.part7[2], shape73), (V2K14MovingAffine18.part7[3], shape42), (V2K14MovingAffine18.part7[7], shape19)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1357 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine18.part8[0], shape60), (V2K14MovingAffine18.part8[2], shape128), (V2K14MovingAffine18.part10[1], shape35), (V2K14MovingAffine18.part10[3], shape128), (V2K14MovingAffine18.part10[6], shape128), (V2K14MovingAffine18.part11[2], shape123), (V2K14MovingAffine18.part11[5], shape128), (V2K14MovingAffine18.part11[7], shape128)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1422 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine18.part12[0], shape122), (V2K14MovingAffine18.part12[1], shape128), (V2K14MovingAffine18.part12[2], shape30), (V2K14MovingAffine18.part12[5], shape58), (V2K14MovingAffine18.part13[2], shape137), (V2K14MovingAffine18.part13[5], shape128), (V2K14MovingAffine18.part13[7], shape128), (V2K14MovingAffine18.part14[7], shape20)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 1388 := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine18.part15[0], shape53), (V2K14MovingAffine18.part15[2], shape68), (V2K14MovingAffine18.part15[3], shape46), (V2K14MovingAffine18.part15[4], shape128)]
theorem part5OK : part5.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part5Size : (part5.map (fun p => p.2.data.masks.length)).sum = 789 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5
theorem count : bindings.length = 44 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK,part5OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 7993 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size,part5Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine18.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra18
