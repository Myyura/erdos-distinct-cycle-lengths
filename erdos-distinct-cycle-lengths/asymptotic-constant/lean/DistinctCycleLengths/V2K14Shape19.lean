module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec76 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (6, 4), (6, 7), (4, 3), (2, 5), (5, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 171), (8, 358), (9, 525), (10, 1043), (11, 2133)], [2133, 1043, 3142, 525, 2648, 1566, 3659, 358, 2355, 1397, 3360, 875, 2878, 1912, 171, 2302, 1208, 3309, 678, 2803, 1717, 3808, 461, 2456, 1502, 3467, 960, 2965, 3974]⟩
def shape76 : Spectrum.Verified := ⟨spec76, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec77 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (6, 7), (6, 5), (7, 4), (4, 2), (5, 3)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 230), (8, 307), (9, 589), (10, 1035), (11, 2069)], [2069, 1035, 3102, 589, 2648, 1606, 3667, 307, 2342, 1336, 3373, 894, 2923, 1909, 3936, 230, 2291, 1261, 3320, 683, 2750, 1696, 469, 2496, 1502, 920, 2957, 1939, 3974]⟩
def shape77 : Spectrum.Verified := ⟨spec77, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec78 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (7, 4), (7, 5), (4, 6), (6, 3), (2, 5)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 205), (8, 341), (9, 555), (10, 1062), (11, 2067)], [2067, 1062, 3125, 555, 2616, 1549, 3614, 341, 2374, 1395, 3424, 894, 2925, 1880, 3915, 205, 2270, 1259, 3320, 742, 2805, 1728, 408, 2443, 3501, 947, 2976, 1941, 3974]⟩
def shape78 : Spectrum.Verified := ⟨spec78, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec79 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (7, 5), (7, 6), (5, 2), (4, 6), (4, 3)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 213), (8, 358), (9, 531), (10, 1067), (11, 2061)], [2061, 1067, 3110, 531, 2590, 1592, 3637, 358, 2411, 1357, 3392, 885, 2936, 1886, 213, 2264, 1278, 3315, 710, 2763, 1773, 3808, 435, 2494, 1432, 3477, 928, 1931, 3974]⟩
def shape79 : Spectrum.Verified := ⟨spec79, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
