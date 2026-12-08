module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec104 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (3, 7), (1, 2), (4, 5), (4, 7), (5, 6), (6, 7)]⟩, [18, 36, 200, 16, 32, 64, 128],
  [(7, 131), (8, 283), (9, 589), (10, 1078), (11, 2144)], [2144, 1078, 3158, 589, 2605, 1659, 3611, 283, 1325, 3405, 854, 2870, 1888, 3840, 131, 1205, 3285, 718, 2734, 1784, 3736, 408, 1454, 3534, 981, 2997]⟩
def shape104 : Spectrum.Verified := ⟨spec104, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec105 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (1, 2), (5, 6), (5, 7), (6, 7), (3, 4)]⟩, [146, 36, 72, 144, 32, 64, 128],
  [(7, 131), (8, 310), (9, 603), (10, 1133), (11, 2061)], [2061, 1133, 3168, 603, 2646, 1590, 3643, 310, 2363, 1371, 3414, 877, 2912, 1792, 131, 2190, 1262, 728, 2773, 1717, 3768, 437, 2488, 1496, 3541, 1006]⟩
def shape105 : Spectrum.Verified := ⟨spec105, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec106 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (1, 2), (5, 7), (5, 6), (7, 6), (3, 4)]⟩, [146, 36, 72, 144, 32, 64, 128],
  [(7, 131), (8, 347), (9, 566), (10, 1133), (11, 2061)], [2061, 1133, 3168, 566, 2619, 1627, 3670, 347, 2390, 1334, 3387, 877, 2912, 1792, 131, 2190, 1262, 693, 2744, 1752, 3797, 472, 2517, 1461, 3512, 1006]⟩
def shape106 : Spectrum.Verified := ⟨spec106, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec107 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (1, 2), (5, 7), (5, 6), (7, 6), (4, 3)]⟩, [146, 36, 72, 144, 32, 64, 128],
  [(7, 131), (8, 347), (9, 566), (10, 1133), (11, 2061)], [2061, 1133, 3168, 566, 2619, 1627, 3670, 347, 2390, 1334, 3387, 877, 2912, 1792, 131, 2190, 1262, 693, 2744, 1752, 3797, 472, 2517, 1461, 3512, 1006]⟩
def shape107 : Spectrum.Verified := ⟨spec107, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
