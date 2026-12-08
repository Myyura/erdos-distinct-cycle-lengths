module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec96 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (7, 5), (6, 7), (6, 3), (2, 5), (3, 4)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 216), (8, 363), (9, 550), (10, 1043), (11, 2061)], [2061, 1043, 3102, 550, 2603, 1589, 3640, 363, 2406, 1400, 3445, 845, 2880, 1886, 216, 2261, 1227, 3270, 2803, 1773, 3808, 435, 2494, 1440, 917, 2968, 1926, 3979]⟩
def shape96 : Spectrum.Verified := ⟨spec96, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec97 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (7, 6), (6, 3), (2, 5), (5, 7), (4, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 235), (8, 294), (9, 531), (10, 1112), (11, 2061)], [2061, 1112, 3157, 531, 2590, 1611, 3654, 294, 2347, 3443, 821, 2872, 1901, 3936, 235, 2278, 1203, 3262, 760, 2805, 1696, 461, 2496, 1429, 3480, 990, 1926, 3979]⟩
def shape97 : Spectrum.Verified := ⟨spec97, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec98 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (7, 6), (7, 5), (4, 2), (6, 3), (3, 5)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 235), (8, 344), (9, 523), (10, 1062), (11, 2069)], [2069, 1062, 3123, 523, 2590, 1581, 3640, 344, 2381, 3435, 851, 2886, 1909, 3936, 235, 2302, 1229, 3288, 736, 1734, 3795, 435, 2470, 1429, 3456, 952, 2989, 1950]⟩
def shape98 : Spectrum.Verified := ⟨spec98, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec99 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (7, 6), (7, 5), (4, 2), (6, 3), (5, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 235), (8, 344), (9, 523), (10, 1062), (11, 2069)], [2069, 1062, 3123, 523, 2590, 1581, 3640, 344, 2381, 3435, 851, 2886, 1909, 3936, 235, 2302, 1229, 3288, 736, 1734, 3795, 435, 2470, 1429, 3456, 952, 2989, 1950]⟩
def shape99 : Spectrum.Verified := ⟨spec99, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
