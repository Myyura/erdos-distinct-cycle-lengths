module
public import DistinctCycleLengths.V2RawBasis

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum

open RawBasis

def data16 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (4, 9), (5, 10), (5, 11), (6, 12), (9, 13), (8, 7), (10, 7), (6, 3), (8, 4), (9, 12), (11, 12), (10, 13), (11, 13)],
  [11826, 4292, 264, 8720, 3104, 4160, 128, 256, 8704, 1024, 2048, 4096, 8192], [(13, 8390), (14, 16979), (15, 32806), (16, 65677), (17, 133419), (18, 265267), (19, 529176), (20, 1053976)]⟩
theorem valid16 : data16.checked = true := by decide +kernel
theorem unique16 : (data16.basis.map Prod.fst).Nodup := by decide +kernel

def data17 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (8, 12), (9, 13), (12, 13), (10, 9), (10, 12), (6, 8), (7, 11), (7, 4), (3, 5), (11, 13)],
  [9778, 2244, 4360, 8720, 1056, 2112, 128, 4352, 8704, 1024, 2048, 4096, 8192], [(13, 14733), (14, 17176), (15, 35477), (16, 65702), (17, 132192), (18, 262219), (19, 524309), (20, 1053995)]⟩
theorem valid17 : data17.checked = true := by decide +kernel
theorem unique17 : (data17.basis.map Prod.fst).Nodup := by decide +kernel

def data18 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (4, 9), (6, 10), (7, 11), (8, 12), (9, 13), (6, 4), (8, 5), (7, 3), (9, 5), (10, 11), (10, 13), (12, 11), (12, 13)],
  [8754, 3268, 4360, 8720, 32, 1088, 2176, 4352, 8704, 1024, 2048, 4096, 8192], [(13, 8235), (14, 16533), (15, 32838), (16, 65816), (17, 132704), (18, 267051), (19, 527558), (20, 1055117)]⟩
theorem valid18 : data18.checked = true := by decide +kernel
theorem unique18 : (data18.basis.map Prod.fst).Nodup := by decide +kernel

def data19 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10), (5, 11), (7, 12), (8, 13), (5, 2), (9, 6), (9, 13), (7, 6), (13, 12), (12, 10), (11, 10), (11, 8)],
  [3634, 68, 12680, 1552, 2080, 64, 4224, 8448, 512, 1024, 2048, 4096, 8192], [(13, 8211), (14, 16683), (15, 37261), (16, 65638), (17, 137408), (18, 264781), (19, 525848), (20, 1049749)]⟩
theorem valid19 : data19.checked = true := by decide +kernel
theorem unique19 : (data19.basis.map Prod.fst).Nodup := by decide +kernel


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum
