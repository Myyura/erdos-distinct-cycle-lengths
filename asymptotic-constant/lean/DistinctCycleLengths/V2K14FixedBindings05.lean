module
public import DistinctCycleLengths.V2K14FixedAffine05
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14FixedBasis06
public import DistinctCycleLengths.V2K14FixedBasis16
public import DistinctCycleLengths.V2K14FixedBasis22
public import DistinctCycleLengths.V2K14FixedBasis23
public import DistinctCycleLengths.V2K14FixedBasis24
public import DistinctCycleLengths.V2K14FixedBasis25
public import DistinctCycleLengths.V2K14FixedBasis26
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings05

open V2MaskGraph

set_option maxRecDepth 10000

def chunk0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows0[0], data91.complete valid91 unique91),
  (V2K14FixedAffine05.rows0[1], data101.complete valid101 unique101),
  (V2K14FixedAffine05.rows0[2], data99.complete valid99 unique99),
  (V2K14FixedAffine05.rows0[3], data100.complete valid100 unique100),
  (V2K14FixedAffine05.rows0[4], data100.complete valid100 unique100),
  (V2K14FixedAffine05.rows0[5], data66.complete valid66 unique66),
  (V2K14FixedAffine05.rows0[6], V2K14Moving.LargeSpectra.data4.complete V2K14Moving.LargeSpectra.valid4 V2K14Moving.LargeSpectra.unique4),
  (V2K14FixedAffine05.rows0[7], V2K14Moving.LargeSpectra.data4.complete V2K14Moving.LargeSpectra.valid4 V2K14Moving.LargeSpectra.unique4)]
private theorem ok0 : chunk0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows1[0], data93.complete valid93 unique93),
  (V2K14FixedAffine05.rows1[1], data24.complete valid24 unique24),
  (V2K14FixedAffine05.rows1[2], data106.complete valid106 unique106),
  (V2K14FixedAffine05.rows1[3], data94.complete valid94 unique94),
  (V2K14FixedAffine05.rows1[4], data94.complete valid94 unique94),
  (V2K14FixedAffine05.rows1[5], data94.complete valid94 unique94),
  (V2K14FixedAffine05.rows1[6], data100.complete valid100 unique100),
  (V2K14FixedAffine05.rows1[7], V2K14Moving.LargeSpectra.data153.complete V2K14Moving.LargeSpectra.valid153 V2K14Moving.LargeSpectra.unique153)]
private theorem ok1 : chunk1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows2[0], data105.complete valid105 unique105),
  (V2K14FixedAffine05.rows2[1], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows2[2], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows2[3], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows2[4], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows2[5], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows2[6], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows2[7], V2K14Moving.Spectra.shape69)]
private theorem ok2 : chunk2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows3[0], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows3[1], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows3[2], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows3[3], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows3[4], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows3[5], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows3[6], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows3[7], V2K14Moving.Spectra.shape69)]
private theorem ok3 : chunk3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows4[0], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows4[1], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows4[2], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows4[3], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows4[4], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows4[5], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows4[6], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows4[7], V2K14Moving.Spectra.shape69)]
private theorem ok4 : chunk4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows5[0], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows5[1], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows5[2], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows5[3], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows5[4], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows5[5], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows5[6], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows5[7], V2K14Moving.Spectra.shape69)]
private theorem ok5 : chunk5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows6[0], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows6[1], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows6[2], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows6[3], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows6[4], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows6[5], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows6[6], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows6[7], V2K14Moving.Spectra.shape69)]
private theorem ok6 : chunk6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine05.rows7[0], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows7[1], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows7[2], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows7[3], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows7[4], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows7[5], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows7[6], V2K14Moving.Spectra.shape69),
  (V2K14FixedAffine05.rows7[7], V2K14Moving.Spectra.shape69)]
private theorem ok7 : chunk7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7]
theorem source : bindings.map Prod.fst = V2K14FixedAffine05.rows := by rfl


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings05
