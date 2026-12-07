module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec88 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 2), (5, 7), (5, 3), (6, 3), (6, 7)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 344), (9, 533), (10, 1062), (11, 2155)], [2155, 1062, 3149, 533, 2686, 1587, 3672, 344, 2355, 3349, 845, 2854, 1899, 3840, 139, 2272, 1197, 3270, 670, 1720, 3795, 467, 2488, 1525, 3486, 966, 2989, 2016]⟩
def shape88 : Spectrum.Verified := ⟨spec88, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec89 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 2), (5, 7), (5, 3), (6, 7), (6, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 344), (9, 533), (10, 1131), (11, 2086)], [2086, 1131, 3149, 533, 2611, 1662, 3672, 344, 1331, 3349, 845, 2923, 1830, 3840, 139, 2221, 1248, 3270, 670, 2744, 3795, 467, 2549, 1464, 3486, 966, 3040, 1965]⟩
def shape89 : Spectrum.Verified := ⟨spec89, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec90 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 2), (7, 6), (7, 5), (6, 3), (5, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 363), (9, 600), (10, 1062), (11, 2069)], [2069, 1062, 3123, 600, 2637, 3691, 363, 2430, 1357, 3416, 819, 2854, 1813, 3840, 139, 2206, 1197, 3256, 723, 2758, 1781, 3808, 480, 1478, 3539, 952, 2989, 1950]⟩
def shape90 : Spectrum.Verified := ⟨spec90, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec91 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 3), (6, 3), (2, 5), (5, 7), (7, 6)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 141), (8, 294), (9, 531), (10, 1112), (11, 2155)], [2155, 1112, 3123, 531, 2680, 1611, 3616, 294, 2381, 3349, 821, 2910, 1901, 3846, 141, 2278, 1237, 3262, 670, 2805, 1734, 427, 2496, 1523, 3480, 952, 2016, 3979]⟩
def shape91 : Spectrum.Verified := ⟨spec91, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
