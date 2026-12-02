module
public import DistinctCycleLengths.RigidStrongEar
public import DistinctCycleLengths.RigidRemoteGeometry
public import DistinctCycleLengths.RigidRemoteLabels
public import DistinctCycleLengths.RigidOldMarkedCycle
public import DistinctCycleLengths.RigidStrongFinish

/-! The strong independent-edge count for every finite simple 3-connected
graph, without an assumption on the availability of a disjoint-edge theorem. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical

namespace LinkModel.Ear
variable {F : Skeleton} {M : LinkModel F} (E : M.Ear)

theorem strong_single (simple : M.Simple) (simpN : E.extended.Simple) (p q : Seg M.inner)
    (prior : M.PairProperty (M.edge p) (M.edge q)) :
    E.extended.PairProperty (M.edge p) (M.edge q) := by
  apply E.strong_single_of_remote simple simpN _ p q prior
  intro r t a b v diff vr vt nr nt
  obtain ⟨x,u,hx,vu,ur⟩ := E.pins.remote_ends M.graph r v vr nr
  obtain ⟨y,w,hy,vw,wt⟩ := E.pins.remote_ends M.graph t v vt nt
  have xy : x≠y := fun eq => diff (hx.symm.trans ((congrArg Subtype.val eq).trans hy))
  have uw : u≠w := by
    intro eq
    apply xy;apply Subtype.ext;apply simple
    exact vu.trans (eq ▸ vw.symm)
  obtain ⟨edge,all⟩ := E.two_pins x y xy
  have branch := E.remote_labels simple r t x y v u w hx hy xy uw vu vw ur wt edge all
  have other := E.remote_extra simple r t a b diff
  rw [E.excess]
  apply (add_le_add_left branch 1).trans
  norm_cast
  convert other using 1
  congr 2
  ext s
  simp only [mem_filter]

end LinkModel.Ear

theorem independent_pair_bound : IndependentPairBound :=
  independent_pair_of_single (fun E => E.strong_single)

end DistinctCycleLengths.RigidApex
