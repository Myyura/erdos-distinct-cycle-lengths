module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec92 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 3), (7, 5), (7, 6), (5, 2), (3, 6)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 141), (8, 344), (9, 619), (10, 1043), (11, 2086)], [2086, 1043, 3125, 619, 2637, 1656, 3678, 344, 1355, 3437, 819, 2837, 1824, 3846, 141, 2219, 1182, 3256, 742, 2752, 1781, 469, 2547, 1478, 3552, 958, 2968, 3979]⟩
def shape92 : Spectrum.Verified := ⟨spec92, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec93 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 3), (7, 5), (7, 6), (5, 2), (6, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 141), (8, 344), (9, 619), (10, 1043), (11, 2086)], [2086, 1043, 3125, 619, 2637, 1656, 3678, 344, 1355, 3437, 819, 2837, 1824, 3846, 141, 2219, 1182, 3256, 742, 2752, 1781, 469, 2547, 1478, 3552, 958, 2968, 3979]⟩
def shape93 : Spectrum.Verified := ⟨spec93, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec94 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (5, 7), (2, 4), (6, 7), (6, 3), (3, 5)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 216), (8, 267), (9, 619), (10, 1062), (11, 2069)], [2069, 1062, 3123, 619, 2686, 1613, 3672, 267, 2334, 1325, 3384, 864, 1862, 3923, 216, 2253, 3307, 691, 2726, 1685, 3712, 467, 2502, 1525, 3552, 952, 2989, 1950]⟩
def shape94 : Spectrum.Verified := ⟨spec94, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec95 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (6, 4), (6, 7), (2, 3), (7, 5), (3, 5)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 171), (8, 363), (9, 518), (10, 1112), (11, 2069)], [2069, 1112, 3149, 518, 2579, 3659, 363, 2430, 1331, 3366, 877, 2936, 1845, 3872, 171, 2238, 1267, 3302, 685, 2744, 1781, 3808, 448, 1432, 3469, 3979]⟩
def shape95 : Spectrum.Verified := ⟨spec95, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
