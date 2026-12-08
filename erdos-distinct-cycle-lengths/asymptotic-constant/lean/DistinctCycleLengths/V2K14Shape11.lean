module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec44 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (5, 6), (5, 7), (6, 4), (4, 3), (3, 7)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 179), (8, 339), (9, 555), (10, 1037), (11, 2118)], [2118, 1037, 3147, 555, 2669, 1574, 3680, 339, 2325, 1374, 3352, 888, 2878, 1909, 3891, 179, 2293, 1214, 3320, 664, 1685, 3795, 480, 2470, 3499, 971, 2957, 1990, 3968]⟩
def shape44 : Spectrum.Verified := ⟨spec44, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec45 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (6, 3), (6, 5), (3, 4), (4, 7), (7, 5)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 166), (8, 307), (9, 525), (10, 1099), (11, 2131)], [2131, 1099, 3096, 525, 2654, 1606, 3605, 307, 2400, 1400, 3371, 830, 1909, 3878, 166, 2293, 1261, 683, 2808, 1760, 3763, 405, 2502, 1502, 3469, 920, 3019, 2003, 3968]⟩
def shape45 : Spectrum.Verified := ⟨spec45, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec46 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (6, 4), (6, 3), (7, 4), (7, 5), (5, 3)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 171), (8, 294), (9, 587), (10, 1107), (11, 2069)], [2069, 1107, 3142, 587, 2654, 1560, 3597, 294, 2355, 1397, 3424, 877, 2936, 3883, 171, 2238, 1272, 3309, 736, 1715, 3750, 397, 2456, 1502, 3531, 966, 3027, 1941, 3968]⟩
def shape46 : Spectrum.Verified := ⟨spec46, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec47 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (6, 4), (6, 5), (4, 7), (7, 3), (5, 3)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 171), (8, 307), (9, 587), (10, 1094), (11, 2069)], [2069, 1094, 3155, 587, 2654, 1549, 3608, 307, 2342, 1397, 3424, 888, 2925, 1854, 3883, 171, 2238, 1261, 3320, 736, 1702, 3763, 408, 2445, 3531, 979, 3014, 1941, 3968]⟩
def shape47 : Spectrum.Verified := ⟨spec47, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
