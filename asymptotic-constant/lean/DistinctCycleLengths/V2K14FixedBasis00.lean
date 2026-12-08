module
public import DistinctCycleLengths.V2RawBasis

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum

open RawBasis

def data0 : Shape := ⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (4, 7), (7, 3), (3, 5), (5, 6), (4, 6)],
  [50, 196, 8, 16, 32, 64, 128], [(7, 203), (8, 326), (9, 533), (10, 1075), (11, 2091)]⟩
theorem valid0 : data0.checked = true := by decide +kernel
theorem unique0 : (data0.basis.map Prod.fst).Nodup := by decide +kernel

def data1 : Shape := ⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (6, 5), (6, 3), (4, 7), (4, 3), (7, 5)],
  [50, 196, 8, 16, 32, 64, 128], [(7, 179), (8, 294), (9, 587), (10, 1037), (11, 2131)]⟩
theorem valid1 : data1.checked = true := by decide +kernel
theorem unique1 : (data1.basis.map Prod.fst).Nodup := by decide +kernel

def data2 : Shape := ⟨9, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (5, 9), (8, 7), (5, 7), (4, 8), (6, 9)],
  [50, 196, 776, 16, 32, 64, 128, 256, 512], [(9, 555), (10, 1301), (11, 2246), (12, 4179), (13, 8333), (14, 16678)]⟩
theorem valid2 : data2.checked = true := by decide +kernel
theorem unique2 : (data2.basis.map Prod.fst).Nodup := by decide +kernel

def data3 : Shape := ⟨9, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (5, 9), (8, 9), (8, 4), (6, 4), (6, 9), (3, 7), (5, 7)],
  [562, 196, 264, 16, 544, 64, 128, 256, 512], [(9, 917), (10, 1165), (11, 2091), (12, 4403), (13, 8262), (14, 16467)]⟩
theorem valid3 : data3.checked = true := by decide +kernel
theorem unique3 : (data3.basis.map Prod.fst).Nodup := by decide +kernel


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum
