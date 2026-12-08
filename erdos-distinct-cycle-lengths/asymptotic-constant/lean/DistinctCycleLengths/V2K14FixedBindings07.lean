module
public import DistinctCycleLengths.V2K14FixedAffine07
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14FixedBasis07
public import DistinctCycleLengths.V2K14FixedBasis15
public import DistinctCycleLengths.V2K14FixedBasis23
public import DistinctCycleLengths.V2K14FixedBasis26
public import DistinctCycleLengths.V2K14FixedBasis27
public import DistinctCycleLengths.V2K14LargeBasis14
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis58
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14Shape39

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings07

open V2MaskGraph

set_option maxRecDepth 10000

def chunk0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows0[0], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows0[1], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows0[2], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows0[3], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows0[4], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows0[5], data28.complete valid28 unique28),
  (V2K14FixedAffine07.rows0[6], V2K14Moving.Spectra.shape156),
  (V2K14FixedAffine07.rows0[7], V2K14Moving.Spectra.shape156)]
private theorem ok0 : chunk0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows1[0], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows1[1], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows1[2], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows1[3], V2K14Moving.LargeSpectra.data58.complete V2K14Moving.LargeSpectra.valid58 V2K14Moving.LargeSpectra.unique58),
  (V2K14FixedAffine07.rows1[4], V2K14Moving.LargeSpectra.data58.complete V2K14Moving.LargeSpectra.valid58 V2K14Moving.LargeSpectra.unique58),
  (V2K14FixedAffine07.rows1[5], V2K14Moving.LargeSpectra.data58.complete V2K14Moving.LargeSpectra.valid58 V2K14Moving.LargeSpectra.unique58),
  (V2K14FixedAffine07.rows1[6], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows1[7], V2K14Moving.MidSpectra.shape135)]
private theorem ok1 : chunk1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows2[0], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows2[1], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows2[2], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows2[3], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows2[4], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows2[5], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows2[6], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows2[7], V2K14Moving.MidSpectra.shape135)]
private theorem ok2 : chunk2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows3[0], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows3[1], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows3[2], V2K14Moving.Spectra.shape156),
  (V2K14FixedAffine07.rows3[3], V2K14Moving.LargeSpectra.data58.complete V2K14Moving.LargeSpectra.valid58 V2K14Moving.LargeSpectra.unique58),
  (V2K14FixedAffine07.rows3[4], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows3[5], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows3[6], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows3[7], V2K14Moving.MidSpectra.shape110)]
private theorem ok3 : chunk3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows4[0], V2K14Moving.Spectra.shape156),
  (V2K14FixedAffine07.rows4[1], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows4[2], V2K14Moving.Spectra.shape156),
  (V2K14FixedAffine07.rows4[3], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows4[4], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows4[5], V2K14Moving.LargeSpectra.data58.complete V2K14Moving.LargeSpectra.valid58 V2K14Moving.LargeSpectra.unique58),
  (V2K14FixedAffine07.rows4[6], V2K14Moving.LargeSpectra.data58.complete V2K14Moving.LargeSpectra.valid58 V2K14Moving.LargeSpectra.unique58),
  (V2K14FixedAffine07.rows4[7], data107.complete valid107 unique107)]
private theorem ok4 : chunk4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows5[0], data107.complete valid107 unique107),
  (V2K14FixedAffine07.rows5[1], data63.complete valid63 unique63),
  (V2K14FixedAffine07.rows5[2], data62.complete valid62 unique62),
  (V2K14FixedAffine07.rows5[3], data108.complete valid108 unique108),
  (V2K14FixedAffine07.rows5[4], data63.complete valid63 unique63),
  (V2K14FixedAffine07.rows5[5], data105.complete valid105 unique105),
  (V2K14FixedAffine07.rows5[6], data94.complete valid94 unique94),
  (V2K14FixedAffine07.rows5[7], data63.complete valid63 unique63)]
private theorem ok5 : chunk5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows6[0], data94.complete valid94 unique94),
  (V2K14FixedAffine07.rows6[1], V2K14Moving.MidSpectra.shape110),
  (V2K14FixedAffine07.rows6[2], V2K14Moving.LargeSpectra.data79.complete V2K14Moving.LargeSpectra.valid79 V2K14Moving.LargeSpectra.unique79),
  (V2K14FixedAffine07.rows6[3], V2K14Moving.MidSpectra.shape127),
  (V2K14FixedAffine07.rows6[4], data63.complete valid63 unique63),
  (V2K14FixedAffine07.rows6[5], V2K14Moving.LargeSpectra.data79.complete V2K14Moving.LargeSpectra.valid79 V2K14Moving.LargeSpectra.unique79),
  (V2K14FixedAffine07.rows6[6], data63.complete valid63 unique63),
  (V2K14FixedAffine07.rows6[7], V2K14Moving.MidSpectra.shape32)]
private theorem ok6 : chunk6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine07.rows7[0], V2K14Moving.MidSpectra.shape32),
  (V2K14FixedAffine07.rows7[1], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows7[2], V2K14Moving.LargeSpectra.data278.complete V2K14Moving.LargeSpectra.valid278 V2K14Moving.LargeSpectra.unique278),
  (V2K14FixedAffine07.rows7[3], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows7[4], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows7[5], V2K14Moving.LargeSpectra.data233.complete V2K14Moving.LargeSpectra.valid233 V2K14Moving.LargeSpectra.unique233),
  (V2K14FixedAffine07.rows7[6], V2K14Moving.MidSpectra.shape135),
  (V2K14FixedAffine07.rows7[7], V2K14Moving.Spectra.shape115)]
private theorem ok7 : chunk7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7]
theorem source : bindings.map Prod.fst = V2K14FixedAffine07.rows := by rfl


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings07
