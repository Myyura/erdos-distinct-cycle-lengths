module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec60 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (5, 6), (5, 7), (6, 3), (7, 4)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 307), (9, 597), (10, 1062), (11, 2125)], [2125, 1062, 3179, 597, 2584, 1651, 307, 2430, 1301, 3416, 870, 2859, 1856, 3853, 139, 2246, 1197, 3296, 734, 2707, 1784, 3765, 440, 2549, 1438, 3539, 1005, 2976, 3974]⟩
def shape60 : Spectrum.Verified := ⟨spec60, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec61 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 3), (4, 6), (2, 5), (6, 7), (7, 5)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 141), (8, 299), (9, 531), (10, 1126), (11, 2133)], [2133, 1126, 3123, 531, 2630, 1653, 3616, 299, 2430, 1357, 3352, 824, 2925, 1886, 3851, 141, 2264, 1259, 3262, 670, 2763, 1784, 422, 2547, 1472, 3477, 949, 3040, 3974]⟩
def shape61 : Spectrum.Verified := ⟨spec61, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec62 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 3), (4, 6), (6, 7), (7, 5), (2, 5)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 141), (8, 299), (9, 614), (10, 1109), (11, 2067)], [2067, 1109, 3142, 614, 2677, 1587, 3616, 299, 2360, 1406, 3437, 845, 2910, 1816, 3851, 141, 2206, 1240, 3275, 747, 2808, 1726, 422, 2485, 1523, 3552, 960, 1941, 3974]⟩
def shape62 : Spectrum.Verified := ⟨spec62, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec63 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (2, 3), (6, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 152), (8, 299), (9, 597), (10, 1030), (11, 2150)], [2150, 1030, 3168, 597, 2611, 1619, 3637, 299, 2381, 1325, 3403, 894, 2840, 1912, 152, 717, 2731, 1739, 3757, 435, 2517, 1461, 3539, 998, 2944, 2016]⟩
def shape63 : Spectrum.Verified := ⟨spec63, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
