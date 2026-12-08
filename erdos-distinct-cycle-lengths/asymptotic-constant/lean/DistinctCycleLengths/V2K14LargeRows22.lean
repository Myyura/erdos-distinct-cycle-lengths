module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis02
public import DistinctCycleLengths.V2K14LargeBasis03
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis12
public import DistinctCycleLengths.V2K14LargeBasis13
public import DistinctCycleLengths.V2K14LargeBasis14
public import DistinctCycleLengths.V2K14LargeBasis15
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis17
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis20
public import DistinctCycleLengths.V2K14LargeBasis21
public import DistinctCycleLengths.V2K14LargeBasis23
public import DistinctCycleLengths.V2K14LargeBasis24
public import DistinctCycleLengths.V2K14LargeBasis25
public import DistinctCycleLengths.V2K14LargeBasis28
public import DistinctCycleLengths.V2K14LargeBasis29
public import DistinctCycleLengths.V2K14LargeBasis31
public import DistinctCycleLengths.V2K14LargeBasis32
public import DistinctCycleLengths.V2K14LargeBasis35
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14LargeBasis40
public import DistinctCycleLengths.V2K14LargeBasis44
public import DistinctCycleLengths.V2K14LargeBasis45
public import DistinctCycleLengths.V2K14LargeBasis46
public import DistinctCycleLengths.V2K14LargeBasis47
public import DistinctCycleLengths.V2K14LargeBasis51
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis55
public import DistinctCycleLengths.V2K14LargeBasis56
public import DistinctCycleLengths.V2K14LargeBasis58
public import DistinctCycleLengths.V2K14LargeBasis60
public import DistinctCycleLengths.V2K14LargeBasis63
public import DistinctCycleLengths.V2K14LargeBasis66
public import DistinctCycleLengths.V2K14LargeBasis67
public import DistinctCycleLengths.V2K14LargeBasis68
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis70
public import DistinctCycleLengths.V2K14LargeBasis71
public import DistinctCycleLengths.V2K14LargeBasis72
public import DistinctCycleLengths.V2K14LargeBasis76
public import DistinctCycleLengths.V2K14LargeBasis78
public import DistinctCycleLengths.V2K14LargeBasis79
public import DistinctCycleLengths.V2K14LargeBasis81
public import DistinctCycleLengths.V2K14LargeBasis82
public import DistinctCycleLengths.V2K14LargeBasis83
public import DistinctCycleLengths.V2K14LargeBasis84
public import DistinctCycleLengths.V2K14LargeBasis87
public import DistinctCycleLengths.V2K14LargeBasis89
public import DistinctCycleLengths.V2K14LargeBasis91
public import DistinctCycleLengths.V2K14LargeBasis96

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows22

open V2MaskGraph V2K14Fixed

set_option maxRecDepth 10000

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part0[1], data349.complete valid349 unique349),
  (V2K14MovingAffine22.part0[3], data357.complete valid357 unique357),
  (V2K14MovingAffine22.part0[4], data213.complete valid213 unique213),
  (V2K14MovingAffine22.part0[5], data314.complete valid314 unique314),
  (V2K14MovingAffine22.part0[6], data214.complete valid214 unique214),
  (V2K14MovingAffine22.part0[7], data153.complete valid153 unique153)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part1[1], data99.complete valid99 unique99),
  (V2K14MovingAffine22.part1[3], data284.complete valid284 unique284),
  (V2K14MovingAffine22.part1[5], data253.complete valid253 unique253),
  (V2K14MovingAffine22.part1[6], data184.complete valid184 unique184),
  (V2K14MovingAffine22.part1[7], data318.complete valid318 unique318),
  (V2K14MovingAffine22.part2[1], data232.complete valid232 unique232)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part2[2], data324.complete valid324 unique324),
  (V2K14MovingAffine22.part2[4], data281.complete valid281 unique281),
  (V2K14MovingAffine22.part2[5], data79.complete valid79 unique79),
  (V2K14MovingAffine22.part2[7], data179.complete valid179 unique179),
  (V2K14MovingAffine22.part3[1], data222.complete valid222 unique222),
  (V2K14MovingAffine22.part3[3], data142.complete valid142 unique142)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part3[4], data184.complete valid184 unique184),
  (V2K14MovingAffine22.part3[5], data213.complete valid213 unique213),
  (V2K14MovingAffine22.part3[7], data84.complete valid84 unique84),
  (V2K14MovingAffine22.part4[1], data204.complete valid204 unique204),
  (V2K14MovingAffine22.part4[2], data312.complete valid312 unique312),
  (V2K14MovingAffine22.part4[3], data306.complete valid306 unique306)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part4[4], data318.complete valid318 unique318),
  (V2K14MovingAffine22.part4[5], data79.complete valid79 unique79),
  (V2K14MovingAffine22.part4[6], data92.complete valid92 unique92),
  (V2K14MovingAffine22.part4[7], data69.complete valid69 unique69),
  (V2K14MovingAffine22.part5[0], data66.complete valid66 unique66),
  (V2K14MovingAffine22.part5[2], data325.complete valid325 unique325)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part5[5], data81.complete valid81 unique81),
  (V2K14MovingAffine22.part5[6], data348.complete valid348 unique348),
  (V2K14MovingAffine22.part5[7], data338.complete valid338 unique338),
  (V2K14MovingAffine22.part6[0], data254.complete valid254 unique254),
  (V2K14MovingAffine22.part6[1], data290.complete valid290 unique290),
  (V2K14MovingAffine22.part6[3], data331.complete valid331 unique331)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part6[4], data328.complete valid328 unique328),
  (V2K14MovingAffine22.part6[6], data223.complete valid223 unique223),
  (V2K14MovingAffine22.part6[7], data271.complete valid271 unique271),
  (V2K14MovingAffine22.part7[2], data277.complete valid277 unique277),
  (V2K14MovingAffine22.part7[3], data52.complete valid52 unique52),
  (V2K14MovingAffine22.part7[4], data155.complete valid155 unique155)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part7[5], data58.complete valid58 unique58),
  (V2K14MovingAffine22.part7[6], data153.complete valid153 unique153),
  (V2K14MovingAffine22.part8[2], data79.complete valid79 unique79),
  (V2K14MovingAffine22.part8[4], data241.complete valid241 unique241),
  (V2K14MovingAffine22.part8[5], data224.complete valid224 unique224),
  (V2K14MovingAffine22.part8[6], data179.complete valid179 unique179)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part8[7], data385.complete valid385 unique385),
  (V2K14MovingAffine22.part9[1], data116.complete valid116 unique116),
  (V2K14MovingAffine22.part9[2], data8.complete valid8 unique8),
  (V2K14MovingAffine22.part9[3], data224.complete valid224 unique224),
  (V2K14MovingAffine22.part9[4], data50.complete valid50 unique50),
  (V2K14MovingAffine22.part9[5], data127.complete valid127 unique127)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part9[6], data79.complete valid79 unique79),
  (V2K14MovingAffine22.part10[0], data115.complete valid115 unique115),
  (V2K14MovingAffine22.part10[1], data60.complete valid60 unique60),
  (V2K14MovingAffine22.part10[3], data181.complete valid181 unique181),
  (V2K14MovingAffine22.part10[6], data131.complete valid131 unique131),
  (V2K14MovingAffine22.part10[7], data334.complete valid334 unique334)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part11[0], data326.complete valid326 unique326),
  (V2K14MovingAffine22.part11[1], data290.complete valid290 unique290),
  (V2K14MovingAffine22.part11[2], data28.complete valid28 unique28),
  (V2K14MovingAffine22.part11[3], data267.complete valid267 unique267),
  (V2K14MovingAffine22.part11[4], data101.complete valid101 unique101),
  (V2K14MovingAffine22.part11[7], data190.complete valid190 unique190)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part12[1], data61.complete valid61 unique61),
  (V2K14MovingAffine22.part12[2], data113.complete valid113 unique113),
  (V2K14MovingAffine22.part12[3], data179.complete valid179 unique179),
  (V2K14MovingAffine22.part12[4], data29.complete valid29 unique29),
  (V2K14MovingAffine22.part12[6], data290.complete valid290 unique290),
  (V2K14MovingAffine22.part12[7], data13.complete valid13 unique13)]
theorem part11_ok : part11.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part13[0], data213.complete valid213 unique213),
  (V2K14MovingAffine22.part13[1], data235.complete valid235 unique235),
  (V2K14MovingAffine22.part13[2], data274.complete valid274 unique274),
  (V2K14MovingAffine22.part13[3], data160.complete valid160 unique160),
  (V2K14MovingAffine22.part13[4], data275.complete valid275 unique275),
  (V2K14MovingAffine22.part13[5], data307.complete valid307 unique307)]
theorem part12_ok : part12.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part13 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part13[6], data64.complete valid64 unique64),
  (V2K14MovingAffine22.part13[7], data28.complete valid28 unique28),
  (V2K14MovingAffine22.part14[0], data64.complete valid64 unique64),
  (V2K14MovingAffine22.part14[3], data69.complete valid69 unique69),
  (V2K14MovingAffine22.part14[5], data179.complete valid179 unique179),
  (V2K14MovingAffine22.part14[6], data222.complete valid222 unique222)]
theorem part13_ok : part13.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part14 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine22.part14[7], data143.complete valid143 unique143),
  (V2K14MovingAffine22.part15[1], data367.complete valid367 unique367),
  (V2K14MovingAffine22.part15[5], data188.complete valid188 unique188),
  (V2K14MovingAffine22.part15[6], data179.complete valid179 unique179),
  (V2K14MovingAffine22.part15[7], data291.complete valid291 unique291)]
theorem part14_ok : part14.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok,part11_ok,part12_ok,part13_ok,part14_ok]
theorem count : bindings.length = 89 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine22.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows22
