module
public import DistinctCycleLengths.V2KernelWheelPayment
public import DistinctCycleLengths.V2PaidKernel0000
public import DistinctCycleLengths.V2PaidKernel0002
public import DistinctCycleLengths.V2DiagonalPaid0008
public import DistinctCycleLengths.V2DiagonalPaid0045
public import DistinctCycleLengths.V2DiagonalPaid0201
public import DistinctCycleLengths.V2DiagonalPaid2877
public import DistinctCycleLengths.V2PaidKernel8033
public import DistinctCycleLengths.V2PaidKernel8034
public import DistinctCycleLengths.V2PaidKernel8035

/-! Generated from the archived C8 kernel certificate. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels
noncomputable section
theorem wheel3 : Coverage (Wheel.graph 3) stateMass kernelPaying := by
  let edge (i : Fin 6) : ZMod 3 ⊕ ZMod 3 := #v[Sum.inl 0,Sum.inl 2,Sum.inr 0,Sum.inl 1,Sum.inr 1,Sum.inr 2][i]
  let vertex (v : Fin 4) : Option (ZMod 3) := #v[some 0,some 1,some 2,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  let matchGraph : Relabelling Kernels.g0 (Wheel.graph 3) := {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex (Kernels.g0 e)) (Wheel.graph 3 (edge e)); unfold RigidApex.SameEnds; decide +kernel }
  exact matchGraph.coverage Kernels.graph0_paid

theorem wheel4 : Coverage (Wheel.graph 4) stateMass kernelPaying := by
  let edge (i : Fin 8) : ZMod 4 ⊕ ZMod 4 := #v[Sum.inl 0,Sum.inl 3,Sum.inr 0,Sum.inl 1,Sum.inl 2,Sum.inr 2,Sum.inr 1,Sum.inr 3][i]
  let vertex (v : Fin 5) : Option (ZMod 4) := #v[some 0,some 2,some 1,some 3,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  let matchGraph : Relabelling Kernels.g2 (Wheel.graph 4) := {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex (Kernels.g2 e)) (Wheel.graph 4 (edge e)); unfold RigidApex.SameEnds; decide +kernel }
  exact matchGraph.coverage Kernels.graph2_paid

theorem wheel5 : Coverage (Wheel.graph 5) stateMass kernelPaying := by
  have row : Kernels.diagonalPackedRow 1 = 106895236424764606914083674226688 := by decide +kernel
  have rowPaid : (Kernels.kernelFromPacked 106895236424764606914083674226688).paid := by
    simpa only [Kernels.diagonalDiagram,row] using Kernels.diagonalPaid8
  let edge (i : Fin 10) : ZMod 5 ⊕ ZMod 5 := #v[Sum.inl 0,Sum.inl 4,Sum.inr 0,Sum.inl 2,Sum.inl 3,Sum.inr 3,Sum.inl 1,Sum.inr 2,Sum.inr 1,Sum.inr 4][i]
  let vertex (v : Fin 6) : Option (ZMod 5) := #v[some 0,some 3,some 2,some 1,some 4,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  let matchGraph : Relabelling (Kernels.kernelFromPacked 106895236424764606914083674226688).graph (Wheel.graph 5) := {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex ((Kernels.kernelFromPacked 106895236424764606914083674226688).graph e)) (Wheel.graph 5 (edge e)); unfold RigidApex.SameEnds; decide +kernel }
  exact matchGraph.coverage rowPaid

theorem wheel6 : Coverage (Wheel.graph 6) stateMass kernelPaying := by
  have row : Kernels.diagonalPackedRow 38 = 8423329562720474396618572745731920384 := by decide +kernel
  have rowPaid : (Kernels.kernelFromPacked 8423329562720474396618572745731920384).paid := by
    simpa only [Kernels.diagonalDiagram,row] using Kernels.diagonalPaid45
  let edge (i : Fin 12) : ZMod 6 ⊕ ZMod 6 := #v[Sum.inl 0,Sum.inl 5,Sum.inr 0,Sum.inl 3,Sum.inl 4,Sum.inr 4,Sum.inl 2,Sum.inl 1,Sum.inr 2,Sum.inr 3,Sum.inr 1,Sum.inr 5][i]
  let vertex (v : Fin 7) : Option (ZMod 6) := #v[some 0,some 4,some 2,some 3,some 1,some 5,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  let matchGraph : Relabelling (Kernels.kernelFromPacked 8423329562720474396618572745731920384).graph (Wheel.graph 6) := {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex ((Kernels.kernelFromPacked 8423329562720474396618572745731920384).graph e)) (Wheel.graph 6 (edge e)); unfold RigidApex.SameEnds; decide +kernel }
  exact matchGraph.coverage rowPaid

theorem wheel7 : Coverage (Wheel.graph 7) stateMass kernelPaying := by
  have row : Kernels.diagonalPackedRow 194 = 644951097862942973687317183689112217426944 := by decide +kernel
  have rowPaid : (Kernels.kernelFromPacked 644951097862942973687317183689112217426944).paid := by
    simpa only [Kernels.diagonalDiagram,row] using Kernels.diagonalPaid201
  let edge (i : Fin 14) : ZMod 7 ⊕ ZMod 7 := #v[Sum.inl 0,Sum.inl 6,Sum.inr 0,Sum.inl 4,Sum.inl 5,Sum.inr 5,Sum.inl 2,Sum.inl 1,Sum.inr 2,Sum.inl 3,Sum.inr 3,Sum.inr 4,Sum.inr 1,Sum.inr 6][i]
  let vertex (v : Fin 8) : Option (ZMod 7) := #v[some 0,some 5,some 2,some 3,some 4,some 1,some 6,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  let matchGraph : Relabelling (Kernels.kernelFromPacked 644951097862942973687317183689112217426944).graph (Wheel.graph 7) := {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex ((Kernels.kernelFromPacked 644951097862942973687317183689112217426944).graph e)) (Wheel.graph 7 (edge e)); unfold RigidApex.SameEnds; decide +kernel }
  exact matchGraph.coverage rowPaid

theorem wheel8 : Coverage (Wheel.graph 8) stateMass kernelPaying := by
  have row : Kernels.diagonalPackedRow 2870 = 48357105308980249642982391299838180618141225904 := by decide +kernel
  have rowPaid : (Kernels.kernelFromPacked 48357105308980249642982391299838180618141225904).paid := by
    simpa only [Kernels.diagonalDiagram,row] using Kernels.diagonalPaid2877
  let edge (i : Fin 16) : ZMod 8 ⊕ ZMod 8 := #v[Sum.inl 0,Sum.inl 7,Sum.inr 0,Sum.inl 5,Sum.inl 6,Sum.inr 6,Sum.inl 2,Sum.inl 1,Sum.inr 2,Sum.inl 3,Sum.inl 4,Sum.inr 4,Sum.inr 3,Sum.inr 5,Sum.inr 1,Sum.inr 7][i]
  let vertex (v : Fin 9) : Option (ZMod 8) := #v[some 0,some 6,some 2,some 4,some 3,some 5,some 1,some 7,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  let matchGraph : Relabelling (Kernels.kernelFromPacked 48357105308980249642982391299838180618141225904).graph (Wheel.graph 8) := {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex ((Kernels.kernelFromPacked 48357105308980249642982391299838180618141225904).graph e)) (Wheel.graph 8 (edge e)); unfold RigidApex.SameEnds; decide +kernel }
  exact matchGraph.coverage rowPaid

def wheel9Iso : Relabelling Kernels.g8033 (Wheel.graph 9) := by
  let edge (i : Fin 18) : ZMod 9 ⊕ ZMod 9 := #v[Sum.inl 0,Sum.inl 8,Sum.inr 0,Sum.inl 6,Sum.inl 7,Sum.inr 7,Sum.inl 2,Sum.inl 1,Sum.inr 2,Sum.inl 4,Sum.inl 5,Sum.inr 5,Sum.inl 3,Sum.inr 4,Sum.inr 3,Sum.inr 6,Sum.inr 1,Sum.inr 8][i]
  let vertex (v : Fin 10) : Option (ZMod 9) := #v[some 0,some 7,some 2,some 5,some 4,some 3,some 6,some 1,some 8,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  exact {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex (Kernels.g8033 e)) (Wheel.graph 9 (edge e)); unfold RigidApex.SameEnds; decide +kernel }

theorem wheel9 : Coverage (Wheel.graph 9) stateMass kernelPaying := by
  exact wheel9Iso.coverage Kernels.graph8033_paid

def wheel10Iso : Relabelling Kernels.g8034 (Wheel.graph 10) := by
  let edge (i : Fin 20) : ZMod 10 ⊕ ZMod 10 := #v[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inr 9][i]
  let vertex (v : Fin 11) : Option (ZMod 10) := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  exact {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex (Kernels.g8034 e)) (Wheel.graph 10 (edge e)); unfold RigidApex.SameEnds; decide +kernel }

theorem wheel10 : Coverage (Wheel.graph 10) stateMass kernelPaying := by
  exact wheel10Iso.coverage Kernels.graph8034_paid

def wheel11Iso : Relabelling Kernels.g8035 (Wheel.graph 11) := by
  let edge (i : Fin 22) : ZMod 11 ⊕ ZMod 11 := #v[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inr 9,Sum.inr 10][i]
  let vertex (v : Fin 12) : Option (ZMod 11) := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,none][v]
  have edgeBij : Function.Bijective edge := ⟨by decide +kernel,by decide +kernel⟩
  have vertBij : Function.Bijective vertex := ⟨by decide +kernel,by decide +kernel⟩
  exact {
    edge := Equiv.ofBijective edge edgeBij,
    vert := Equiv.ofBijective vertex vertBij,
    incidence := by change ∀ e, RigidApex.SameEnds (TwoTrees.onEnds vertex (Kernels.g8035 e)) (Wheel.graph 11 (edge e)); unfold RigidApex.SameEnds; decide +kernel }

theorem wheel11 : Coverage (Wheel.graph 11) stateMass kernelPaying := by
  exact wheel11Iso.coverage Kernels.graph8035_paid

theorem wheel_all {n : ℕ} [NeZero n] (large : 3 ≤ n) : Coverage (Wheel.graph n) stateMass kernelPaying := by
  by_cases tail : 12 ≤ n
  · exact Wheel.covered tail
  have upper : n ≤ 11 := by omega
  interval_cases n
  · exact wheel3
  · exact wheel4
  · exact wheel5
  · exact wheel6
  · exact wheel7
  · exact wheel8
  · exact wheel9
  · exact wheel10
  · exact wheel11

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels
