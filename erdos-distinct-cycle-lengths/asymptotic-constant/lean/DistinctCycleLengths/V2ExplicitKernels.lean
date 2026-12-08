module
public import DistinctCycleLengths.V2PaidKernel0000
public import DistinctCycleLengths.V2PaidKernel0001
public import DistinctCycleLengths.V2PaidKernel0002
public import DistinctCycleLengths.V2PaidKernel0003
public import DistinctCycleLengths.V2PaidKernel0004
public import DistinctCycleLengths.V2PaidKernel0005
public import DistinctCycleLengths.V2PaidKernel0006
public import DistinctCycleLengths.V2PaidKernel5544
public import DistinctCycleLengths.V2PaidKernel5545
public import DistinctCycleLengths.V2PaidKernel5561
public import DistinctCycleLengths.V2PaidKernel5571
public import DistinctCycleLengths.V2PaidKernel5574
public import DistinctCycleLengths.V2PaidKernel5576
public import DistinctCycleLengths.V2PaidKernel5580
public import DistinctCycleLengths.V2PaidKernel5585
public import DistinctCycleLengths.V2PaidKernel5587
public import DistinctCycleLengths.V2PaidKernel5595
public import DistinctCycleLengths.V2PaidKernel5598
public import DistinctCycleLengths.V2PaidKernel5599
public import DistinctCycleLengths.V2PaidKernel5712
public import DistinctCycleLengths.V2PaidKernel5714
public import DistinctCycleLengths.V2PaidKernel5719
public import DistinctCycleLengths.V2PaidKernel5725
public import DistinctCycleLengths.V2PaidKernel5748
public import DistinctCycleLengths.V2PaidKernel5750
public import DistinctCycleLengths.V2PaidKernel5755
public import DistinctCycleLengths.V2PaidKernel5763
public import DistinctCycleLengths.V2PaidKernel5794
public import DistinctCycleLengths.V2PaidKernel6119
public import DistinctCycleLengths.V2PaidKernel6341
public import DistinctCycleLengths.V2PaidKernel6380
public import DistinctCycleLengths.V2PaidKernel6417
public import DistinctCycleLengths.V2PaidKernel8032
public import DistinctCycleLengths.V2PaidKernel8033
public import DistinctCycleLengths.V2PaidKernel8034
public import DistinctCycleLengths.V2PaidKernel8035
public import DistinctCycleLengths.V2KernelCatalogueReduction

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
/-- Each entry stores its archive row number, physical graph, and checked payment. -/
def explicitRows : Vector (ℕ × {d : KernelDiagram // d.paid}) 36 := #v[
  (0,⟨⟨6,4,g0⟩,graph0_paid⟩),
  (1,⟨⟨9,6,g1⟩,graph1_paid⟩),
  (2,⟨⟨8,5,g2⟩,graph2_paid⟩),
  (3,⟨⟨12,8,g3⟩,graph3_paid⟩),
  (4,⟨⟨12,8,g4⟩,graph4_paid⟩),
  (5,⟨⟨11,7,g5⟩,graph5_paid⟩),
  (6,⟨⟨11,7,g6⟩,graph6_paid⟩),
  (5544,⟨⟨18,11,g5544⟩,graph5544_paid⟩),
  (5545,⟨⟨18,11,g5545⟩,graph5545_paid⟩),
  (5561,⟨⟨18,11,g5561⟩,graph5561_paid⟩),
  (5571,⟨⟨18,11,g5571⟩,graph5571_paid⟩),
  (5574,⟨⟨18,11,g5574⟩,graph5574_paid⟩),
  (5576,⟨⟨18,11,g5576⟩,graph5576_paid⟩),
  (5580,⟨⟨18,11,g5580⟩,graph5580_paid⟩),
  (5585,⟨⟨18,11,g5585⟩,graph5585_paid⟩),
  (5587,⟨⟨18,11,g5587⟩,graph5587_paid⟩),
  (5595,⟨⟨18,11,g5595⟩,graph5595_paid⟩),
  (5598,⟨⟨18,11,g5598⟩,graph5598_paid⟩),
  (5599,⟨⟨18,11,g5599⟩,graph5599_paid⟩),
  (5712,⟨⟨18,11,g5712⟩,graph5712_paid⟩),
  (5714,⟨⟨18,11,g5714⟩,graph5714_paid⟩),
  (5719,⟨⟨18,11,g5719⟩,graph5719_paid⟩),
  (5725,⟨⟨18,11,g5725⟩,graph5725_paid⟩),
  (5748,⟨⟨18,11,g5748⟩,graph5748_paid⟩),
  (5750,⟨⟨18,11,g5750⟩,graph5750_paid⟩),
  (5755,⟨⟨18,11,g5755⟩,graph5755_paid⟩),
  (5763,⟨⟨18,11,g5763⟩,graph5763_paid⟩),
  (5794,⟨⟨18,11,g5794⟩,graph5794_paid⟩),
  (6119,⟨⟨18,11,g6119⟩,graph6119_paid⟩),
  (6341,⟨⟨18,11,g6341⟩,graph6341_paid⟩),
  (6380,⟨⟨18,11,g6380⟩,graph6380_paid⟩),
  (6417,⟨⟨18,11,g6417⟩,graph6417_paid⟩),
  (8032,⟨⟨23,15,g8032⟩,graph8032_paid⟩),
  (8033,⟨⟨18,10,g8033⟩,graph8033_paid⟩),
  (8034,⟨⟨20,11,g8034⟩,graph8034_paid⟩),
  (8035,⟨⟨22,12,g8035⟩,graph8035_paid⟩)]

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
