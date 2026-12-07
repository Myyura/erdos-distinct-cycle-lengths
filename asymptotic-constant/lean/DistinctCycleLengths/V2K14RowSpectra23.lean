module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2K14ShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra23
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part11[4], shape74), (V2K14MovingAffine23.part11[5], shape21), (V2K14MovingAffine23.part11[6], shape113), (V2K14MovingAffine23.part11[7], shape7), (V2K14MovingAffine23.part12[0], shape113), (V2K14MovingAffine23.part12[1], shape7), (V2K14MovingAffine23.part12[2], shape113), (V2K14MovingAffine23.part12[3], shape7)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 129 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part12[4], shape30), (V2K14MovingAffine23.part12[5], shape9), (V2K14MovingAffine23.part12[6], shape29), (V2K14MovingAffine23.part12[7], shape7), (V2K14MovingAffine23.part13[0], shape13), (V2K14MovingAffine23.part13[1], shape110), (V2K14MovingAffine23.part13[2], shape14), (V2K14MovingAffine23.part13[3], shape31)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 96 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part13[4], shape32), (V2K14MovingAffine23.part13[5], shape11), (V2K14MovingAffine23.part13[6], shape103), (V2K14MovingAffine23.part13[7], shape27), (V2K14MovingAffine23.part14[0], shape112), (V2K14MovingAffine23.part14[1], shape14), (V2K14MovingAffine23.part14[2], shape12), (V2K14MovingAffine23.part14[3], shape111)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 120 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part14[4], shape8), (V2K14MovingAffine23.part14[5], shape35), (V2K14MovingAffine23.part14[6], shape114), (V2K14MovingAffine23.part14[7], shape7), (V2K14MovingAffine23.part15[0], shape24), (V2K14MovingAffine23.part15[1], shape104), (V2K14MovingAffine23.part15[2], shape33), (V2K14MovingAffine23.part15[3], shape8)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 108 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine23.part15[4], shape10), (V2K14MovingAffine23.part15[5], shape30), (V2K14MovingAffine23.part15[6], shape10), (V2K14MovingAffine23.part15[7], shape30)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 42 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4
theorem count : bindings.length = 36 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 495 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine23.rows.filter (fun r => r.edges ≤ 15)).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.Spectra.V2K14RowSpectra23
