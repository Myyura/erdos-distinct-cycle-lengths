module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis04
public import DistinctCycleLengths.V2K14LargeBasis05
public import DistinctCycleLengths.V2K14LargeBasis09
public import DistinctCycleLengths.V2K14LargeBasis10
public import DistinctCycleLengths.V2K14LargeBasis15
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis21
public import DistinctCycleLengths.V2K14LargeBasis24
public import DistinctCycleLengths.V2K14LargeBasis28
public import DistinctCycleLengths.V2K14LargeBasis33
public import DistinctCycleLengths.V2K14LargeBasis34
public import DistinctCycleLengths.V2K14LargeBasis35
public import DistinctCycleLengths.V2K14LargeBasis36
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14LargeBasis39
public import DistinctCycleLengths.V2K14LargeBasis40
public import DistinctCycleLengths.V2K14LargeBasis43
public import DistinctCycleLengths.V2K14LargeBasis44
public import DistinctCycleLengths.V2K14LargeBasis45
public import DistinctCycleLengths.V2K14LargeBasis46
public import DistinctCycleLengths.V2K14LargeBasis51
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis55
public import DistinctCycleLengths.V2K14LargeBasis57
public import DistinctCycleLengths.V2K14LargeBasis59
public import DistinctCycleLengths.V2K14LargeBasis60
public import DistinctCycleLengths.V2K14LargeBasis61
public import DistinctCycleLengths.V2K14LargeBasis62
public import DistinctCycleLengths.V2K14LargeBasis66
public import DistinctCycleLengths.V2K14LargeBasis67
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis72
public import DistinctCycleLengths.V2K14LargeBasis73
public import DistinctCycleLengths.V2K14LargeBasis74
public import DistinctCycleLengths.V2K14LargeBasis76
public import DistinctCycleLengths.V2K14LargeBasis79
public import DistinctCycleLengths.V2K14LargeBasis84
public import DistinctCycleLengths.V2K14LargeBasis86

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows19

open V2MaskGraph V2K14Fixed

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part0[1], data289.complete valid289 unique289),
  (V2K14MovingAffine19.part0[2], data289.complete valid289 unique289),
  (V2K14MovingAffine19.part0[4], data99.complete valid99 unique99),
  (V2K14MovingAffine19.part0[5], data318.complete valid318 unique318),
  (V2K14MovingAffine19.part0[6], data318.complete valid318 unique318),
  (V2K14MovingAffine19.part0[7], data247.complete valid247 unique247)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part1[0], data270.complete valid270 unique270),
  (V2K14MovingAffine19.part1[1], data339.complete valid339 unique339),
  (V2K14MovingAffine19.part1[2], data84.complete valid84 unique84),
  (V2K14MovingAffine19.part1[3], data318.complete valid318 unique318),
  (V2K14MovingAffine19.part1[4], data294.complete valid294 unique294),
  (V2K14MovingAffine19.part1[5], data214.complete valid214 unique214)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part1[6], data181.complete valid181 unique181),
  (V2K14MovingAffine19.part1[7], data181.complete valid181 unique181),
  (V2K14MovingAffine19.part2[0], data207.complete valid207 unique207),
  (V2K14MovingAffine19.part2[1], data154.complete valid154 unique154),
  (V2K14MovingAffine19.part2[2], data160.complete valid160 unique160),
  (V2K14MovingAffine19.part2[3], data160.complete valid160 unique160)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part2[4], data137.complete valid137 unique137),
  (V2K14MovingAffine19.part2[5], data179.complete valid179 unique179),
  (V2K14MovingAffine19.part2[6], data179.complete valid179 unique179),
  (V2K14MovingAffine19.part3[7], data22.complete valid22 unique22),
  (V2K14MovingAffine19.part4[0], data22.complete valid22 unique22),
  (V2K14MovingAffine19.part7[0], data86.complete valid86 unique86)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part7[1], data86.complete valid86 unique86),
  (V2K14MovingAffine19.part7[2], data85.complete valid85 unique85),
  (V2K14MovingAffine19.part7[3], data85.complete valid85 unique85),
  (V2K14MovingAffine19.part7[4], data250.complete valid250 unique250),
  (V2K14MovingAffine19.part7[5], data290.complete valid290 unique290),
  (V2K14MovingAffine19.part7[6], data79.complete valid79 unique79)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part7[7], data79.complete valid79 unique79),
  (V2K14MovingAffine19.part8[0], data270.complete valid270 unique270),
  (V2K14MovingAffine19.part8[1], data248.complete valid248 unique248),
  (V2K14MovingAffine19.part8[2], data143.complete valid143 unique143),
  (V2K14MovingAffine19.part8[3], data179.complete valid179 unique179),
  (V2K14MovingAffine19.part8[4], data179.complete valid179 unique179)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part8[5], data179.complete valid179 unique179),
  (V2K14MovingAffine19.part8[6], data206.complete valid206 unique206),
  (V2K14MovingAffine19.part8[7], data206.complete valid206 unique206),
  (V2K14MovingAffine19.part9[0], data179.complete valid179 unique179),
  (V2K14MovingAffine19.part9[1], data179.complete valid179 unique179),
  (V2K14MovingAffine19.part9[2], data179.complete valid179 unique179)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part10[0], data23.complete valid23 unique23),
  (V2K14MovingAffine19.part10[7], data43.complete valid43 unique43),
  (V2K14MovingAffine19.part11[0], data277.complete valid277 unique277),
  (V2K14MovingAffine19.part11[1], data277.complete valid277 unique277),
  (V2K14MovingAffine19.part11[2], data299.complete valid299 unique299),
  (V2K14MovingAffine19.part11[3], data156.complete valid156 unique156)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part11[4], data156.complete valid156 unique156),
  (V2K14MovingAffine19.part11[5], data277.complete valid277 unique277),
  (V2K14MovingAffine19.part11[6], data236.complete valid236 unique236),
  (V2K14MovingAffine19.part11[7], data288.complete valid288 unique288),
  (V2K14MovingAffine19.part12[0], data264.complete valid264 unique264),
  (V2K14MovingAffine19.part12[1], data344.complete valid344 unique344)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part12[2], data269.complete valid269 unique269),
  (V2K14MovingAffine19.part12[3], data134.complete valid134 unique134),
  (V2K14MovingAffine19.part12[4], data337.complete valid337 unique337),
  (V2K14MovingAffine19.part12[5], data243.complete valid243 unique243),
  (V2K14MovingAffine19.part12[6], data147.complete valid147 unique147),
  (V2K14MovingAffine19.part12[7], data268.complete valid268 unique268)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part13[0], data141.complete valid141 unique141),
  (V2K14MovingAffine19.part13[1], data160.complete valid160 unique160),
  (V2K14MovingAffine19.part13[3], data221.complete valid221 unique221),
  (V2K14MovingAffine19.part13[4], data172.complete valid172 unique172),
  (V2K14MovingAffine19.part13[5], data231.complete valid231 unique231),
  (V2K14MovingAffine19.part13[6], data245.complete valid245 unique245)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part13[7], data133.complete valid133 unique133),
  (V2K14MovingAffine19.part14[1], data43.complete valid43 unique43),
  (V2K14MovingAffine19.part14[2], data19.complete valid19 unique19),
  (V2K14MovingAffine19.part14[3], data304.complete valid304 unique304),
  (V2K14MovingAffine19.part14[4], data304.complete valid304 unique304),
  (V2K14MovingAffine19.part14[5], data184.complete valid184 unique184)]
theorem part11_ok : part11.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine19.part15[0], data112.complete valid112 unique112),
  (V2K14MovingAffine19.part15[1], data63.complete valid63 unique63),
  (V2K14MovingAffine19.part15[3], data38.complete valid38 unique38),
  (V2K14MovingAffine19.part15[5], data40.complete valid40 unique40)]
theorem part12_ok : part12.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok,part11_ok,part12_ok]
theorem count : bindings.length = 76 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine19.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows19
