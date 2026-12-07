module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec100 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (7, 6), (7, 5), (6, 3), (2, 4), (5, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 235), (8, 344), (9, 550), (10, 1035), (11, 2069)], [2069, 1035, 3102, 550, 2611, 1581, 3640, 344, 2381, 1363, 3398, 2923, 1909, 3936, 235, 2302, 1248, 717, 2776, 1734, 3795, 435, 2470, 1464, 3501, 917, 2944, 1950]⟩
def shape100 : Spectrum.Verified := ⟨spec100, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec101 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (7, 6), (7, 5), (6, 3), (2, 5), (4, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 235), (8, 344), (9, 550), (10, 1043), (11, 2061)], [2061, 1043, 3102, 550, 2603, 1589, 3640, 344, 2389, 1355, 3398, 2931, 1901, 3936, 235, 2278, 1272, 3317, 717, 2752, 1758, 435, 2494, 1440, 917, 2968, 1926, 3979]⟩
def shape101 : Spectrum.Verified := ⟨spec101, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec102 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (2, 6), (3, 7), (5, 4), (5, 6), (1, 3), (4, 7), (7, 6)]⟩, [18, 100, 136, 16, 32, 64, 128],
  [(7, 155), (8, 304), (9, 517), (10, 1101), (11, 2150)], [2150, 1101, 3115, 517, 2659, 1608, 3630, 304, 2390, 3355, 2899, 3870, 155, 2301, 1238, 3248, 670, 2808, 1747, 427, 2509, 1510, 3456, 942, 3016, 2019]⟩
def shape102 : Spectrum.Verified := ⟨spec102, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec103 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (2, 6), (4, 7), (5, 7), (5, 3), (1, 3), (6, 7), (4, 6)]⟩, [146, 100, 8, 144, 32, 64, 128],
  [(7, 219), (8, 278), (9, 517), (10, 1131), (11, 2091)], [2091, 1131, 3136, 517, 2606, 1646, 278, 2365, 1405, 787, 2872, 1912, 219, 2288, 1200, 3227, 734, 3742, 461, 2534, 1446, 3469, 968, 3043, 1955, 3976]⟩
def shape103 : Spectrum.Verified := ⟨spec103, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
