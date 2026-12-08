module
public import DistinctCycleLengths.V2CertifiedArea

/-! Separate the catalogue rows, whose metric labels are finite data,
from the entropy assertion for all remaining irreducible simple kernels. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh SimpleGraph RigidApex TwoTrees
open scoped Classical
noncomputable section

structure KernelDiagram where
  m : ℕ
  n : ℕ
  graph : Edges m n

def KernelDiagram.represents {E V : Type} (d : KernelDiagram) (g : E → V × V) : Prop :=
  Nonempty (Relabelling d.graph g)

/-- Finite labels on this graph use the two common states. -/
def KernelDiagram.paid (d : KernelDiagram) : Prop := Coverage d.graph stateMass kernelPaying

/-- The physical weights and the unscaled CKPT10 entropy inequality. -/
def KernelDiagram.hasEntropyWeights (d : KernelDiagram) : Prop :=
  ∃ w : ↥(cycles d.graph) → ℝ, (∀ c, 0 ≤ w c ∧ w c ≤ 1/2) ∧
    (∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1) ∧
    (3398/1557 : ℝ) * (d.m - (d.n : ℝ) + 1) ≤ ∑ c, entropyValue (w c)

theorem KernelDiagram.paid_of_entropy {d : KernelDiagram} (h : d.hasEntropyWeights) : d.paid := by
  obtain ⟨w,hw,load,budget⟩ := h
  apply kernel_payment_of_weights d.graph w (fun c => (hw c).1) load
  have pos : 0 ≤ alpha := by norm_num [alpha,kappa,beta]
  have eq : alpha * (3398/1557 : ℝ) = 2 := by norm_num [alpha,kappa,beta]
  simpa only [←mul_assoc,eq] using mul_le_mul_of_nonneg_left budget pos

/-- Canonically number the vertices and original edges of a finite graph.
Only its presentation changes, including when the order within some
unoriented endpoint pair changes. -/
def numberedKernel {E V : Type} [Fintype E] [Fintype V] (g : E → V × V) : KernelDiagram :=
  ⟨Fintype.card E, Fintype.card V, fun i =>
    onEnds (Fintype.equivFin V) (g ((Fintype.equivFin E).symm i))⟩

theorem numbered_represents {E V : Type} [Fintype E] [Fintype V] (g : E → V × V) :
    (numberedKernel g).represents g := by
  refine ⟨(Relabelling.symm (g:=g) (h:=(numberedKernel g).graph) ?_)⟩
  exact ⟨Fintype.equivFin E,Fintype.equivFin V,fun e => Or.inl (by change _ = onEnds _ (g ((Fintype.equivFin E).symm ((Fintype.equivFin E) e))); rw [Equiv.symm_apply_apply]; rfl)⟩

/-- The family of explicitly paid rows can be removed from both remaining
proof obligations. The other finite rows may use their own metric
witnesses. Off the full catalogue the independent graph input is
exactly the physical cycle-weight inequality. -/
theorem coefficient_bound_of_catalogue_and_entropy {I J : Type}
    (explicit : I → KernelDiagram) (rest : J → KernelDiagram)
    (checked : ∀ i, (explicit i).paid) (finite : ∀ j, (rest j).paid)
    (outside : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
      (∀ i, ¬(explicit i).represents (ends H)) →
      (∀ j, ¬(rest j).represents (ends H)) →
      (numberedKernel (ends H)).hasEntropyWeights) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 := by
  apply coefficient_bound_of_kernel_payments
  intro W _ _ H _ conn cut
  by_cases first : ∃ i, (explicit i).represents (ends H)
  · obtain ⟨i,⟨iso⟩⟩ := first
    exact iso.coverage (checked i)
  by_cases other : ∃ j, (rest j).represents (ends H)
  · obtain ⟨j,⟨iso⟩⟩ := other
    exact iso.coverage (finite j)
  obtain ⟨iso⟩ := numbered_represents (ends H)
  exact iso.coverage (KernelDiagram.paid_of_entropy (outside H conn cut (not_exists.mp first) (not_exists.mp other)))

end
end DistinctCycleLengths.V2.TwoState.Hull
