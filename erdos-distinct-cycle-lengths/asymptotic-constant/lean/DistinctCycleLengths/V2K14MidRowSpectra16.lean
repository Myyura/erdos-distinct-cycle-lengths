module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2K14MidShapeTable

/-! The topology checks refer directly to the previously verified source rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra16
open V2MaskGraph V2K14Fixed
set_option maxRecDepth 8000

def part0 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine16.part10[7], shape3), (V2K14MovingAffine16.part11[0], shape3), (V2K14MovingAffine16.part11[1], shape3), (V2K14MovingAffine16.part11[2], shape3), (V2K14MovingAffine16.part11[3], shape3), (V2K14MovingAffine16.part11[4], shape22), (V2K14MovingAffine16.part11[5], shape22), (V2K14MovingAffine16.part11[6], shape21)]
theorem part0OK : part0.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part0Size : (part0.map (fun p => p.2.data.masks.length)).sum = 872 := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine16.part11[7], shape56), (V2K14MovingAffine16.part12[0], shape105), (V2K14MovingAffine16.part12[1], shape105), (V2K14MovingAffine16.part12[2], shape72), (V2K14MovingAffine16.part12[3], shape61), (V2K14MovingAffine16.part12[4], shape61), (V2K14MovingAffine16.part12[5], shape32), (V2K14MovingAffine16.part12[6], shape39)]
theorem part1OK : part1.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part1Size : (part1.map (fun p => p.2.data.masks.length)).sum = 1595 := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine16.part12[7], shape39), (V2K14MovingAffine16.part13[0], shape39), (V2K14MovingAffine16.part13[1], shape39), (V2K14MovingAffine16.part13[3], shape105), (V2K14MovingAffine16.part13[4], shape105), (V2K14MovingAffine16.part13[5], shape85), (V2K14MovingAffine16.part13[6], shape85), (V2K14MovingAffine16.part14[1], shape41)]
theorem part2OK : part2.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part2Size : (part2.map (fun p => p.2.data.masks.length)).sum = 1602 := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine16.part14[5], shape72), (V2K14MovingAffine16.part14[7], shape4), (V2K14MovingAffine16.part15[0], shape61), (V2K14MovingAffine16.part15[1], shape61), (V2K14MovingAffine16.part15[2], shape61), (V2K14MovingAffine16.part15[3], shape61), (V2K14MovingAffine16.part15[4], shape61), (V2K14MovingAffine16.part15[5], shape61)]
theorem part3OK : part3.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part3Size : (part3.map (fun p => p.2.data.masks.length)).sum = 1545 := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [(V2K14MovingAffine16.part15[7], shape5)]
theorem part4OK : part4.all (fun p => Spectrum.aligned p.1 p.2) = true := by decide +kernel
theorem part4Size : (part4.map (fun p => p.2.data.masks.length)).sum = 109 := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4
theorem count : bindings.length = 33 := by decide
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0OK,part1OK,part2OK,part3OK,part4OK]
theorem cycles : (bindings.map (fun p => p.2.data.masks.length)).sum = 5723 := by
  norm_num [bindings,part0Size,part1Size,part2Size,part3Size,part4Size]

theorem sourceRows : bindings.map (fun p => p.1.sourceIndex) =
    ((V2K14MovingAffine16.rows.filter (fun r => (16 ≤ r.edges && r.edges ≤ 21))).map AffineRow.sourceIndex) := by
  decide +kernel

end DistinctCycleLengths.V2K14Moving.MidSpectra.V2K14MidRowSpectra16
