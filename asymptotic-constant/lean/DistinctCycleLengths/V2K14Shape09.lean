module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec36 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (4, 3), (6, 5), (6, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 269), (9, 563), (10, 1126)], [1126, 563, 1621, 269, 1387, 830, 1880, 139, 1261, 696, 1758, 390, 1504, 949, 2003]⟩
def shape36 : Spectrum.Verified := ⟨spec36, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec37 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (5, 7), (3, 6), (4, 6), (4, 7)]⟩, [154, 100, 136, 16, 32, 64, 128],
  [(7, 215), (8, 295), (9, 555), (10, 1100)], [1100, 555, 1639, 295, 1387, 780, 1856, 215, 1179, 764, 1712, 496, 1468, 987, 1943]⟩
def shape37 : Spectrum.Verified := ⟨spec37, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec38 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (5, 7), (3, 6), (4, 7), (4, 6)]⟩, [154, 100, 136, 16, 32, 64, 128],
  [(7, 215), (8, 295), (9, 588), (10, 1067)], [1067, 588, 1639, 295, 1292, 875, 1856, 215, 1276, 667, 1712, 496, 1499, 956, 1943]⟩
def shape38 : Spectrum.Verified := ⟨spec38, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec39 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (4, 6), (4, 7), (5, 6), (5, 3), (3, 7)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 171), (8, 331), (9, 563), (10, 1045), (11, 2118)], [2118, 1045, 3155, 563, 2677, 1574, 3680, 331, 2317, 1374, 3352, 888, 2878, 1901, 3883, 171, 2285, 1214, 3320, 664, 1677, 3787, 480, 2470, 3507, 979, 2965, 1990, 3968]⟩
def shape39 : Spectrum.Verified := ⟨spec39, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
