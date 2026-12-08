module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec40 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (4, 6), (4, 7), (6, 3), (5, 7), (5, 3)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 171), (8, 331), (9, 550), (10, 1107), (11, 2069)], [2069, 1107, 3142, 550, 2611, 1653, 3680, 331, 2398, 1304, 3341, 877, 2936, 3883, 171, 2238, 1272, 3309, 653, 2712, 1758, 3787, 480, 1459, 3494, 966, 3027, 1941, 3968]⟩
def shape40 : Spectrum.Verified := ⟨spec40, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec41 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (4, 6), (4, 7), (6, 3), (7, 5), (5, 3)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 171), (8, 331), (9, 550), (10, 1107), (11, 2069)], [2069, 1107, 3142, 550, 2611, 1653, 3680, 331, 2398, 1304, 3341, 877, 2936, 3883, 171, 2238, 1272, 3309, 653, 2712, 1758, 3787, 480, 1459, 3494, 966, 3027, 1941, 3968]⟩
def shape41 : Spectrum.Verified := ⟨spec41, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec42 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (4, 6), (4, 7), (6, 5), (3, 5), (7, 3)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 171), (8, 331), (9, 563), (10, 1045), (11, 2118)], [2118, 1045, 3155, 563, 2677, 1574, 3680, 331, 2317, 1374, 3352, 888, 2878, 1901, 3883, 171, 2285, 1214, 3320, 664, 1677, 3787, 480, 2470, 3507, 979, 2965, 1990, 3968]⟩
def shape42 : Spectrum.Verified := ⟨spec42, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec43 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (4, 6), (7, 4), (6, 3), (7, 5), (5, 3)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 171), (8, 331), (9, 550), (10, 1107), (11, 2069)], [2069, 1107, 3142, 550, 2611, 1653, 3680, 331, 2398, 1304, 3341, 877, 2936, 3883, 171, 2238, 1272, 3309, 653, 2712, 1758, 3787, 480, 1459, 3494, 966, 3027, 1941, 3968]⟩
def shape43 : Spectrum.Verified := ⟨spec43, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
