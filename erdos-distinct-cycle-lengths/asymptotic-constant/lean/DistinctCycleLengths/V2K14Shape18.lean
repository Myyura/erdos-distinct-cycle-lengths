module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec72 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 7), (4, 6), (7, 5), (5, 2), (6, 3)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 205), (8, 299), (9, 597), (10, 1043), (11, 2086)], [2086, 1043, 3125, 597, 2675, 1606, 3680, 299, 2317, 1336, 3358, 894, 2904, 1901, 3915, 205, 2283, 1246, 3320, 664, 1675, 3757, 486, 2496, 1525, 947, 2965, 1952, 3974]⟩
def shape72 : Spectrum.Verified := ⟨spec72, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec73 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 7), (6, 4), (6, 3), (2, 5), (7, 5)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 205), (8, 299), (9, 550), (10, 1043), (11, 2133)], [2133, 1043, 3142, 550, 2675, 1589, 3680, 299, 2430, 1336, 3437, 781, 2904, 1822, 3915, 205, 2200, 1246, 3211, 747, 1784, 3757, 486, 2483, 1525, 3488, 960, 2965, 3974]⟩
def shape73 : Spectrum.Verified := ⟨spec73, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec74 : Spectrum := ⟨⟨8, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (5, 8), (4, 2), (4, 3), (8, 6), (8, 7)]⟩, [306, 68, 136, 16, 288, 64, 128, 256],
  [(8, 267), (9, 525), (10, 1203), (11, 2261)], [2261, 1203, 3174, 525, 2776, 1726, 3691, 267, 2526, 1464, 3437, 774, 3027, 1973, 3936]⟩
def shape74 : Spectrum.Verified := ⟨spec74, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec75 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (6, 4), (6, 3), (4, 7), (2, 5), (5, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 171), (8, 294), (9, 589), (10, 1043), (11, 2133)], [2133, 1043, 3142, 589, 2584, 1630, 3595, 294, 2419, 1333, 3424, 875, 1912, 3885, 171, 2302, 1208, 3309, 742, 2739, 1781, 3744, 397, 2520, 1438, 3531, 960, 2965, 3974]⟩
def shape75 : Spectrum.Verified := ⟨spec75, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
