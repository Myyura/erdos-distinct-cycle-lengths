module
public import DistinctCycleLengths.V2K14FixedAffine13
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14FixedBasis02
public import DistinctCycleLengths.V2K14FixedBasis04
public import DistinctCycleLengths.V2K14FixedBasis05
public import DistinctCycleLengths.V2K14FixedBasis06
public import DistinctCycleLengths.V2K14FixedBasis07
public import DistinctCycleLengths.V2K14FixedBasis11
public import DistinctCycleLengths.V2K14FixedBasis15
public import DistinctCycleLengths.V2K14FixedBasis17
public import DistinctCycleLengths.V2K14FixedBasis19
public import DistinctCycleLengths.V2K14FixedBasis20
public import DistinctCycleLengths.V2K14FixedBasis21
public import DistinctCycleLengths.V2K14FixedBasis22
public import DistinctCycleLengths.V2K14FixedBasis23
public import DistinctCycleLengths.V2K14FixedBasis24
public import DistinctCycleLengths.V2K14FixedBasis25
public import DistinctCycleLengths.V2K14FixedBasis26
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis58
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis86
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14Shape28

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings13

open V2MaskGraph

set_option maxRecDepth 10000

def chunk0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows0[0], data45.complete valid45 unique45),
  (V2K14FixedAffine13.rows0[1], data45.complete valid45 unique45),
  (V2K14FixedAffine13.rows0[2], data47.complete valid47 unique47),
  (V2K14FixedAffine13.rows0[3], data44.complete valid44 unique44),
  (V2K14FixedAffine13.rows0[4], data105.complete valid105 unique105),
  (V2K14FixedAffine13.rows0[5], data63.complete valid63 unique63),
  (V2K14FixedAffine13.rows0[6], V2K14Moving.LargeSpectra.data28.complete V2K14Moving.LargeSpectra.valid28 V2K14Moving.LargeSpectra.unique28),
  (V2K14FixedAffine13.rows0[7], V2K14Moving.Spectra.shape87)]
private theorem ok0 : chunk0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows1[0], V2K14Moving.Spectra.shape87),
  (V2K14FixedAffine13.rows1[1], data96.complete valid96 unique96),
  (V2K14FixedAffine13.rows1[2], data97.complete valid97 unique97),
  (V2K14FixedAffine13.rows1[3], data95.complete valid95 unique95),
  (V2K14FixedAffine13.rows1[4], data84.complete valid84 unique84),
  (V2K14FixedAffine13.rows1[5], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows1[6], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows1[7], V2K14Moving.Spectra.shape21)]
private theorem ok1 : chunk1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows2[0], V2K14Moving.Spectra.shape21),
  (V2K14FixedAffine13.rows2[1], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine13.rows2[2], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine13.rows2[3], V2K14Moving.LargeSpectra.data277.complete V2K14Moving.LargeSpectra.valid277 V2K14Moving.LargeSpectra.unique277),
  (V2K14FixedAffine13.rows2[4], V2K14Moving.LargeSpectra.data277.complete V2K14Moving.LargeSpectra.valid277 V2K14Moving.LargeSpectra.unique277),
  (V2K14FixedAffine13.rows2[5], data27.complete valid27 unique27),
  (V2K14FixedAffine13.rows2[6], V2K14Moving.MidSpectra.shape41),
  (V2K14FixedAffine13.rows2[7], V2K14Moving.MidSpectra.shape32)]
private theorem ok2 : chunk2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows3[0], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows3[1], V2K14Moving.Spectra.shape18),
  (V2K14FixedAffine13.rows3[2], data18.complete valid18 unique18),
  (V2K14FixedAffine13.rows3[3], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine13.rows3[4], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine13.rows3[5], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine13.rows3[6], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine13.rows3[7], V2K14Moving.Spectra.shape115)]
private theorem ok3 : chunk3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows4[0], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine13.rows4[1], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine13.rows4[2], V2K14Moving.MidSpectra.shape61),
  (V2K14FixedAffine13.rows4[3], V2K14Moving.MidSpectra.shape61),
  (V2K14FixedAffine13.rows4[4], data88.complete valid88 unique88),
  (V2K14FixedAffine13.rows4[5], data103.complete valid103 unique103),
  (V2K14FixedAffine13.rows4[6], data87.complete valid87 unique87),
  (V2K14FixedAffine13.rows4[7], data96.complete valid96 unique96)]
private theorem ok4 : chunk4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows5[0], data71.complete valid71 unique71),
  (V2K14FixedAffine13.rows5[1], data83.complete valid83 unique83),
  (V2K14FixedAffine13.rows5[2], data85.complete valid85 unique85),
  (V2K14FixedAffine13.rows5[3], data70.complete valid70 unique70),
  (V2K14FixedAffine13.rows5[4], data89.complete valid89 unique89),
  (V2K14FixedAffine13.rows5[5], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows5[6], V2K14Moving.LargeSpectra.data66.complete V2K14Moving.LargeSpectra.valid66 V2K14Moving.LargeSpectra.unique66),
  (V2K14FixedAffine13.rows5[7], V2K14Moving.LargeSpectra.data28.complete V2K14Moving.LargeSpectra.valid28 V2K14Moving.LargeSpectra.unique28)]
private theorem ok5 : chunk5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows6[0], data82.complete valid82 unique82),
  (V2K14FixedAffine13.rows6[1], data76.complete valid76 unique76),
  (V2K14FixedAffine13.rows6[2], data71.complete valid71 unique71),
  (V2K14FixedAffine13.rows6[3], V2K14Moving.LargeSpectra.data344.complete V2K14Moving.LargeSpectra.valid344 V2K14Moving.LargeSpectra.unique344),
  (V2K14FixedAffine13.rows6[4], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows6[5], V2K14Moving.LargeSpectra.data233.complete V2K14Moving.LargeSpectra.valid233 V2K14Moving.LargeSpectra.unique233),
  (V2K14FixedAffine13.rows6[6], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows6[7], data20.complete valid20 unique20)]
private theorem ok6 : chunk6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine13.rows7[0], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows7[1], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows7[2], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows7[3], data29.complete valid29 unique29),
  (V2K14FixedAffine13.rows7[4], data8.complete valid8 unique8),
  (V2K14FixedAffine13.rows7[5], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows7[6], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine13.rows7[7], V2K14Moving.Spectra.shape0)]
private theorem ok7 : chunk7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7]
theorem source : bindings.map Prod.fst = V2K14FixedAffine13.rows := by rfl


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings13
