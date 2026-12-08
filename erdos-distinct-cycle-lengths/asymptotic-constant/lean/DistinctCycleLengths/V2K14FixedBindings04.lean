module
public import DistinctCycleLengths.V2K14FixedAffine04
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14FixedBasis14
public import DistinctCycleLengths.V2K14FixedBasis15
public import DistinctCycleLengths.V2K14FixedBasis16
public import DistinctCycleLengths.V2K14FixedBasis23
public import DistinctCycleLengths.V2K14FixedBasis24
public import DistinctCycleLengths.V2K14FixedBasis25
public import DistinctCycleLengths.V2K14FixedBasis26
public import DistinctCycleLengths.V2K14FixedBasis27
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14LargeBasis56
public import DistinctCycleLengths.V2K14LargeBasis80
public import DistinctCycleLengths.V2K14LargeBasis82
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14Shape31

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings04

open V2MaskGraph

set_option maxRecDepth 10000

def chunk0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows0[0], V2K14Moving.Spectra.shape119),
  (V2K14FixedAffine04.rows0[1], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine04.rows0[2], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine04.rows0[3], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine04.rows0[4], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine04.rows0[5], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine04.rows0[6], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine04.rows0[7], V2K14Moving.Spectra.shape115)]
private theorem ok0 : chunk0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows1[0], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine04.rows1[1], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine04.rows1[2], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine04.rows1[3], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine04.rows1[4], V2K14Moving.Spectra.shape82),
  (V2K14FixedAffine04.rows1[5], V2K14Moving.Spectra.shape82),
  (V2K14FixedAffine04.rows1[6], V2K14Moving.Spectra.shape127),
  (V2K14FixedAffine04.rows1[7], V2K14Moving.Spectra.shape127)]
private theorem ok1 : chunk1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows2[0], V2K14Moving.Spectra.shape127),
  (V2K14FixedAffine04.rows2[1], V2K14Moving.Spectra.shape127),
  (V2K14FixedAffine04.rows2[2], V2K14Moving.Spectra.shape127),
  (V2K14FixedAffine04.rows2[3], V2K14Moving.Spectra.shape127),
  (V2K14FixedAffine04.rows2[4], V2K14Moving.LargeSpectra.data66.complete V2K14Moving.LargeSpectra.valid66 V2K14Moving.LargeSpectra.unique66),
  (V2K14FixedAffine04.rows2[5], V2K14Moving.LargeSpectra.data66.complete V2K14Moving.LargeSpectra.valid66 V2K14Moving.LargeSpectra.unique66),
  (V2K14FixedAffine04.rows2[6], data59.complete valid59 unique59),
  (V2K14FixedAffine04.rows2[7], data59.complete valid59 unique59)]
private theorem ok2 : chunk2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows3[0], data59.complete valid59 unique59),
  (V2K14FixedAffine04.rows3[1], data107.complete valid107 unique107),
  (V2K14FixedAffine04.rows3[2], data107.complete valid107 unique107),
  (V2K14FixedAffine04.rows3[3], data107.complete valid107 unique107),
  (V2K14FixedAffine04.rows3[4], V2K14Moving.LargeSpectra.data153.complete V2K14Moving.LargeSpectra.valid153 V2K14Moving.LargeSpectra.unique153),
  (V2K14FixedAffine04.rows3[5], V2K14Moving.LargeSpectra.data153.complete V2K14Moving.LargeSpectra.valid153 V2K14Moving.LargeSpectra.unique153),
  (V2K14FixedAffine04.rows3[6], V2K14Moving.LargeSpectra.data328.complete V2K14Moving.LargeSpectra.valid328 V2K14Moving.LargeSpectra.unique328),
  (V2K14FixedAffine04.rows3[7], V2K14Moving.LargeSpectra.data328.complete V2K14Moving.LargeSpectra.valid328 V2K14Moving.LargeSpectra.unique328)]
private theorem ok3 : chunk3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows4[0], data108.complete valid108 unique108),
  (V2K14FixedAffine04.rows4[1], data108.complete valid108 unique108),
  (V2K14FixedAffine04.rows4[2], V2K14Moving.Spectra.shape101),
  (V2K14FixedAffine04.rows4[3], V2K14Moving.Spectra.shape101),
  (V2K14FixedAffine04.rows4[4], V2K14Moving.LargeSpectra.data320.complete V2K14Moving.LargeSpectra.valid320 V2K14Moving.LargeSpectra.unique320),
  (V2K14FixedAffine04.rows4[5], V2K14Moving.LargeSpectra.data320.complete V2K14Moving.LargeSpectra.valid320 V2K14Moving.LargeSpectra.unique320),
  (V2K14FixedAffine04.rows4[6], data100.complete valid100 unique100),
  (V2K14FixedAffine04.rows4[7], data100.complete valid100 unique100)]
private theorem ok4 : chunk4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows5[0], data100.complete valid100 unique100),
  (V2K14FixedAffine04.rows5[1], data100.complete valid100 unique100),
  (V2K14FixedAffine04.rows5[2], V2K14Moving.LargeSpectra.data320.complete V2K14Moving.LargeSpectra.valid320 V2K14Moving.LargeSpectra.unique320),
  (V2K14FixedAffine04.rows5[3], data100.complete valid100 unique100),
  (V2K14FixedAffine04.rows5[4], data100.complete valid100 unique100),
  (V2K14FixedAffine04.rows5[5], V2K14Moving.LargeSpectra.data66.complete V2K14Moving.LargeSpectra.valid66 V2K14Moving.LargeSpectra.unique66),
  (V2K14FixedAffine04.rows5[6], V2K14Moving.LargeSpectra.data66.complete V2K14Moving.LargeSpectra.valid66 V2K14Moving.LargeSpectra.unique66),
  (V2K14FixedAffine04.rows5[7], data102.complete valid102 unique102)]
private theorem ok5 : chunk5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows6[0], data102.complete valid102 unique102),
  (V2K14FixedAffine04.rows6[1], data102.complete valid102 unique102),
  (V2K14FixedAffine04.rows6[2], V2K14Moving.LargeSpectra.data320.complete V2K14Moving.LargeSpectra.valid320 V2K14Moving.LargeSpectra.unique320),
  (V2K14FixedAffine04.rows6[3], V2K14Moving.LargeSpectra.data320.complete V2K14Moving.LargeSpectra.valid320 V2K14Moving.LargeSpectra.unique320),
  (V2K14FixedAffine04.rows6[4], data65.complete valid65 unique65),
  (V2K14FixedAffine04.rows6[5], V2K14Moving.LargeSpectra.data329.complete V2K14Moving.LargeSpectra.valid329 V2K14Moving.LargeSpectra.unique329),
  (V2K14FixedAffine04.rows6[6], data99.complete valid99 unique99),
  (V2K14FixedAffine04.rows6[7], V2K14Moving.LargeSpectra.data224.complete V2K14Moving.LargeSpectra.valid224 V2K14Moving.LargeSpectra.unique224)]
private theorem ok6 : chunk6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine04.rows7[0], V2K14Moving.LargeSpectra.data224.complete V2K14Moving.LargeSpectra.valid224 V2K14Moving.LargeSpectra.unique224),
  (V2K14FixedAffine04.rows7[1], V2K14Moving.LargeSpectra.data224.complete V2K14Moving.LargeSpectra.valid224 V2K14Moving.LargeSpectra.unique224),
  (V2K14FixedAffine04.rows7[2], data98.complete valid98 unique98),
  (V2K14FixedAffine04.rows7[3], data98.complete valid98 unique98),
  (V2K14FixedAffine04.rows7[4], data98.complete valid98 unique98),
  (V2K14FixedAffine04.rows7[5], data92.complete valid92 unique92),
  (V2K14FixedAffine04.rows7[6], data92.complete valid92 unique92),
  (V2K14FixedAffine04.rows7[7], data60.complete valid60 unique60)]
private theorem ok7 : chunk7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7]
theorem source : bindings.map Prod.fst = V2K14FixedAffine04.rows := by rfl


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings04
