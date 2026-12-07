module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec56 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (4, 7), (6, 5), (6, 3), (5, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 333), (9, 563), (10, 1062), (11, 2133)], [2133, 1062, 3187, 563, 2662, 1557, 3648, 333, 2328, 1387, 894, 2859, 1880, 3853, 139, 2270, 1197, 3320, 696, 2797, 1694, 454, 2451, 1504, 3509, 1013, 2976, 2003, 3974]⟩
def shape56 : Spectrum.Verified := ⟨spec56, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec57 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (4, 7), (6, 5), (6, 7), (5, 3)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 333), (9, 563), (10, 1126), (11, 2069)], [2069, 1126, 3187, 563, 2598, 1621, 3648, 333, 2392, 1323, 3390, 894, 2923, 1816, 3853, 139, 2206, 1261, 3320, 696, 2733, 1758, 454, 2515, 1440, 1013, 3040, 1939, 3974]⟩
def shape57 : Spectrum.Verified := ⟨spec57, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec58 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (4, 7), (7, 6), (6, 5), (3, 5)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 333), (9, 614), (10, 1075), (11, 2069)], [2069, 1075, 3110, 614, 2675, 1621, 3648, 333, 2392, 1406, 3435, 811, 2878, 1816, 3853, 139, 2206, 1208, 3245, 749, 2808, 1758, 454, 2515, 1525, 3552, 928, 1939, 3974]⟩
def shape58 : Spectrum.Verified := ⟨spec58, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec59 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 2), (5, 6), (5, 3), (6, 7), (7, 4)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 307), (9, 533), (10, 1126), (11, 2125)], [2125, 1126, 3115, 533, 2648, 1651, 3646, 307, 2430, 1365, 3352, 806, 2923, 1856, 3853, 139, 2246, 1261, 3232, 670, 2771, 1784, 440, 2549, 1502, 3475, 941, 3040, 3974]⟩
def shape59 : Spectrum.Verified := ⟨spec59, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
