module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec52 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (3, 4), (4, 6), (2, 5), (5, 7), (7, 6)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 141), (8, 299), (9, 531), (10, 1109), (11, 2150)], [2150, 1109, 3123, 531, 2677, 1606, 3616, 299, 2381, 1406, 3352, 824, 2910, 1901, 3851, 141, 2283, 1240, 3262, 670, 2808, 1739, 422, 2496, 1523, 3477, 949, 2016, 3974]⟩
def shape52 : Spectrum.Verified := ⟨spec52, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec53 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (3, 6), (7, 5), (7, 4), (5, 2), (6, 4)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 166), (8, 341), (9, 589), (10, 1043), (11, 2091)], [2091, 1043, 3128, 589, 2662, 1630, 3701, 341, 2430, 1350, 3437, 792, 2867, 1803, 3872, 166, 2189, 1205, 3230, 747, 2752, 1784, 499, 2520, 1504, 3531, 2965, 1965, 3974]⟩
def shape53 : Spectrum.Verified := ⟨spec53, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec54 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (4, 5), (7, 5), (7, 6), (3, 6)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 280), (9, 597), (10, 1126), (11, 2086)], [2086, 1126, 3136, 597, 2675, 1587, 3605, 280, 845, 2923, 1835, 3853, 139, 2221, 1261, 734, 2808, 1720, 3742, 403, 2485, 1525, 966, 3040, 1952, 3974]⟩
def shape54 : Spectrum.Verified := ⟨spec54, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec55 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (4, 7), (6, 3), (6, 5), (5, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 333), (9, 550), (10, 1075), (11, 2133)], [2133, 1075, 3174, 550, 2675, 1557, 3648, 333, 2328, 1406, 3371, 875, 1880, 3853, 139, 2270, 1208, 3309, 685, 2808, 1694, 454, 2451, 1525, 3488, 992, 2997, 2003, 3974]⟩
def shape55 : Spectrum.Verified := ⟨spec55, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
