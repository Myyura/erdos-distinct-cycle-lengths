module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec80 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (2, 4), (5, 3), (5, 7), (3, 6), (7, 6)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 277), (9, 600), (10, 1062), (11, 2155)], [2155, 1062, 3149, 600, 2611, 3605, 277, 2430, 1331, 3416, 845, 2854, 1899, 3840, 139, 2272, 1197, 3270, 723, 2744, 1781, 3742, 414, 1464, 3539, 966, 2989, 2016]⟩
def shape80 : Spectrum.Verified := ⟨spec80, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec81 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (2, 4), (6, 3), (6, 7), (3, 5), (7, 5)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 294), (9, 619), (10, 1045), (11, 2136)], [2136, 1045, 3149, 619, 2611, 1662, 3622, 294, 1331, 3435, 845, 2837, 1880, 3840, 139, 2259, 1182, 3270, 736, 2744, 3757, 429, 2549, 1464, 3552, 966, 2974, 2003]⟩
def shape81 : Spectrum.Verified := ⟨spec81, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec82 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (2, 4), (6, 7), (6, 3), (7, 5), (3, 5)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 363), (9, 550), (10, 1112), (11, 2069)], [2069, 1112, 3149, 550, 2611, 3691, 363, 2430, 1331, 3366, 845, 2904, 1813, 3840, 139, 2206, 1235, 3270, 685, 2744, 1781, 3808, 480, 1464, 3501, 966, 3027, 1950]⟩
def shape82 : Spectrum.Verified := ⟨spec82, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec83 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (2, 4), (6, 7), (6, 3), (7, 5), (5, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 363), (9, 550), (10, 1112), (11, 2069)], [2069, 1112, 3149, 550, 2611, 3691, 363, 2430, 1331, 3366, 845, 2904, 1813, 3840, 139, 2206, 1235, 3270, 685, 2744, 1781, 3808, 480, 1464, 3501, 966, 3027, 1950]⟩
def shape83 : Spectrum.Verified := ⟨spec83, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
