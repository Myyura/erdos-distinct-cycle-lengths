module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec108 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (1, 3), (2, 4), (5, 7), (5, 6), (7, 6)]⟩, [146, 36, 72, 144, 32, 64, 128],
  [(7, 133), (8, 267), (9, 603), (10, 1078), (11, 2157)], [2157, 1078, 3163, 603, 2614, 1645, 3584, 267, 2406, 1341, 3408, 848, 2877, 1894, 133, 2280, 1203, 3294, 734, 2739, 1768, 398, 2531, 1464, 3000, 2019]⟩
def shape108 : Spectrum.Verified := ⟨spec108, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec109 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (3, 6), (3, 7), (2, 4), (2, 3), (4, 5), (6, 5), (6, 7), (5, 7)]⟩, [50, 4, 200, 16, 32, 64, 128],
  [(7, 139), (8, 262), (9, 536), (10, 1077), (11, 2144), (12, 4181)], [4181, 2144, 6197, 1077, 5216, 3157, 7168, 536, 4685, 6701, 1581, 3661, 262, 4435, 6451, 1331, 3411, 4939, 6955, 1835, 3915, 139, 4318, 6334, 1214, 3294, 659, 4806, 6822, 1702, 3782, 397, 4568, 6584, 1464, 3544, 917, 5056, 7072, 1952, 4032]⟩
def shape109 : Spectrum.Verified := ⟨spec109, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec110 : Spectrum := ⟨⟨8, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (3, 6), (4, 7), (4, 8), (3, 2), (5, 7), (5, 2), (6, 7), (6, 8)]⟩, [434, 4, 72, 400, 32, 64, 128, 256],
  [(8, 262), (9, 600), (10, 1043), (11, 2157), (12, 4269)], [4269, 2157, 6336, 1043, 5310, 3198, 600, 4853, 2613, 6808, 1611, 5862, 3622, 7819, 262, 4523, 2411, 1301, 5560, 3448, 5107, 2867, 1869, 6112, 3872, 8077]⟩
def shape110 : Spectrum.Verified := ⟨spec110, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec111 : Spectrum := ⟨⟨8, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (3, 6), (4, 7), (5, 8), (6, 8), (4, 2), (7, 5), (7, 8), (3, 2)]⟩, [434, 4, 72, 144, 288, 64, 128, 256],
  [(8, 437), (9, 523), (10, 1112), (11, 2264), (12, 4102)], [4102, 2264, 1112, 3200, 523, 4621, 2771, 6869, 1619, 5717, 437, 4531, 2413, 6507, 1517, 5611, 3381, 7475, 958, 5048, 2918, 7008, 2022, 6112, 3902, 7992]⟩
def shape111 : Spectrum.Verified := ⟨spec111, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
