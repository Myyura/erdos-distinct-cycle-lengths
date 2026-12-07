module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2K14ShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra07
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part0[0], shape0), (V2K14MovingAffine07.part0[1], shape0), (V2K14MovingAffine07.part0[2], shape127), (V2K14MovingAffine07.part0[3], shape51), (V2K14MovingAffine07.part0[4], shape51), (V2K14MovingAffine07.part0[5], shape51), (V2K14MovingAffine07.part0[6], shape51), (V2K14MovingAffine07.part0[7], shape127)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 234 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part1[0], shape3), (V2K14MovingAffine07.part1[1], shape127), (V2K14MovingAffine07.part1[2], shape127), (V2K14MovingAffine07.part1[3], shape51), (V2K14MovingAffine07.part1[4], shape115), (V2K14MovingAffine07.part1[5], shape115), (V2K14MovingAffine07.part1[6], shape115), (V2K14MovingAffine07.part1[7], shape51)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 340 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part2[0], shape90), (V2K14MovingAffine07.part2[1], shape119), (V2K14MovingAffine07.part2[2], shape119), (V2K14MovingAffine07.part2[3], shape119), (V2K14MovingAffine07.part2[4], shape119), (V2K14MovingAffine07.part2[5], shape119), (V2K14MovingAffine07.part2[6], shape0), (V2K14MovingAffine07.part2[7], shape119)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 347 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part3[0], shape127), (V2K14MovingAffine07.part3[1], shape0), (V2K14MovingAffine07.part3[2], shape1), (V2K14MovingAffine07.part3[3], shape127), (V2K14MovingAffine07.part3[4], shape105), (V2K14MovingAffine07.part3[5], shape127), (V2K14MovingAffine07.part3[6], shape127), (V2K14MovingAffine07.part3[7], shape69)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 277 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part4[0], shape86), (V2K14MovingAffine07.part4[1], shape59), (V2K14MovingAffine07.part4[2], shape0), (V2K14MovingAffine07.part4[3], shape156), (V2K14MovingAffine07.part4[4], shape127), (V2K14MovingAffine07.part4[5], shape127), (V2K14MovingAffine07.part4[6], shape67), (V2K14MovingAffine07.part4[7], shape142)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 303 := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part5[0], shape45), (V2K14MovingAffine07.part5[1], shape120), (V2K14MovingAffine07.part5[2], shape67), (V2K14MovingAffine07.part5[3], shape54), (V2K14MovingAffine07.part5[4], shape143), (V2K14MovingAffine07.part5[5], shape71), (V2K14MovingAffine07.part5[6], shape93), (V2K14MovingAffine07.part5[7], shape83)]
theorem part5OK : part5.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part5Size : (part5.map (fun p => p.2.data.masks.length)).sum = 273 := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part6[0], shape143), (V2K14MovingAffine07.part6[1], shape67), (V2K14MovingAffine07.part6[2], shape99), (V2K14MovingAffine07.part6[3], shape98), (V2K14MovingAffine07.part6[4], shape148), (V2K14MovingAffine07.part6[5], shape132), (V2K14MovingAffine07.part6[6], shape155), (V2K14MovingAffine07.part6[7], shape155)]
theorem part6OK : part6.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part6Size : (part6.map (fun p => p.2.data.masks.length)).sum = 346 := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part7[0], shape71), (V2K14MovingAffine07.part7[1], shape57), (V2K14MovingAffine07.part7[2], shape142), (V2K14MovingAffine07.part7[3], shape143), (V2K14MovingAffine07.part7[4], shape155), (V2K14MovingAffine07.part7[5], shape143), (V2K14MovingAffine07.part7[6], shape69), (V2K14MovingAffine07.part7[7], shape143)]
theorem part7OK : part7.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part7Size : (part7.map (fun p => p.2.data.masks.length)).sum = 347 := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part8[0], shape148), (V2K14MovingAffine07.part8[1], shape76), (V2K14MovingAffine07.part8[2], shape143), (V2K14MovingAffine07.part8[3], shape155), (V2K14MovingAffine07.part8[4], shape142), (V2K14MovingAffine07.part8[5], shape148), (V2K14MovingAffine07.part8[6], shape157), (V2K14MovingAffine07.part8[7], shape142)]
theorem part8OK : part8.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part8Size : (part8.map (fun p => p.2.data.masks.length)).sum = 395 := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part9[0], shape128), (V2K14MovingAffine07.part9[1], shape128), (V2K14MovingAffine07.part9[2], shape128), (V2K14MovingAffine07.part9[3], shape16), (V2K14MovingAffine07.part9[4], shape0), (V2K14MovingAffine07.part9[5], shape69), (V2K14MovingAffine07.part9[6], shape105), (V2K14MovingAffine07.part9[7], shape119)]
theorem part9OK : part9.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part9Size : (part9.map (fun p => p.2.data.masks.length)).sum = 287 := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part10[0], shape16), (V2K14MovingAffine07.part10[1], shape105), (V2K14MovingAffine07.part10[2], shape105), (V2K14MovingAffine07.part10[3], shape0), (V2K14MovingAffine07.part10[4], shape69), (V2K14MovingAffine07.part10[5], shape108), (V2K14MovingAffine07.part10[6], shape115), (V2K14MovingAffine07.part10[7], shape119)]
theorem part10OK : part10.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part10Size : (part10.map (fun p => p.2.data.masks.length)).sum = 237 := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part11[0], shape69), (V2K14MovingAffine07.part11[1], shape119), (V2K14MovingAffine07.part11[2], shape105), (V2K14MovingAffine07.part11[3], shape119), (V2K14MovingAffine07.part11[4], shape18), (V2K14MovingAffine07.part11[5], shape119), (V2K14MovingAffine07.part11[6], shape0), (V2K14MovingAffine07.part11[7], shape69)]
theorem part11OK : part11.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part11Size : (part11.map (fun p => p.2.data.masks.length)).sum = 262 := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part12[0], shape16), (V2K14MovingAffine07.part12[1], shape119), (V2K14MovingAffine07.part12[2], shape69), (V2K14MovingAffine07.part12[3], shape115), (V2K14MovingAffine07.part12[4], shape105), (V2K14MovingAffine07.part12[5], shape105), (V2K14MovingAffine07.part12[6], shape69), (V2K14MovingAffine07.part12[7], shape69)]
theorem part12OK : part12.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part12Size : (part12.map (fun p => p.2.data.masks.length)).sum = 262 := by decide +kernel

def part13 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part13[0], shape115), (V2K14MovingAffine07.part13[1], shape115), (V2K14MovingAffine07.part13[2], shape16), (V2K14MovingAffine07.part13[3], shape119), (V2K14MovingAffine07.part13[4], shape51), (V2K14MovingAffine07.part13[5], shape51), (V2K14MovingAffine07.part13[6], shape69), (V2K14MovingAffine07.part13[7], shape137)]
theorem part13OK : part13.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part13Size : (part13.map (fun p => p.2.data.masks.length)).sum = 314 := by decide +kernel

def part14 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part14[0], shape119), (V2K14MovingAffine07.part14[1], shape69), (V2K14MovingAffine07.part14[2], shape69), (V2K14MovingAffine07.part14[3], shape16), (V2K14MovingAffine07.part14[4], shape115), (V2K14MovingAffine07.part14[5], shape115), (V2K14MovingAffine07.part14[6], shape115), (V2K14MovingAffine07.part14[7], shape119)]
theorem part14OK : part14.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part14Size : (part14.map (fun p => p.2.data.masks.length)).sum = 347 := by decide +kernel

def part15 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine07.part15[0], shape119), (V2K14MovingAffine07.part15[1], shape69), (V2K14MovingAffine07.part15[2], shape127), (V2K14MovingAffine07.part15[3], shape127), (V2K14MovingAffine07.part15[4], shape156), (V2K14MovingAffine07.part15[5], shape156), (V2K14MovingAffine07.part15[6], shape133), (V2K14MovingAffine07.part15[7], shape0)]
theorem part15OK : part15.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part15Size : (part15.map (fun p => p.2.data.masks.length)).sum = 352 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15
theorem count : bindings.length = 128 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK,part5OK,part6OK,part7OK,part8OK,part9OK,part10OK,part11OK,part12OK,part13OK,part14OK,part15OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 4923 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size,part5Size,part6Size,part7Size,part8Size,part9Size,part10Size,part11Size,part12Size,part13Size,part14Size,part15Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine07.rows.filter (fun r => r.edges ≤ 15)).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra07
