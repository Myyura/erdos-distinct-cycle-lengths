module
public import DistinctCycleLengths.StructureStationDetach
public import DistinctCycleLengths.StationParityPath

/-! Parity transfer for a remaining rooted expression. A transfer keeps
both terminal paths and internal circuits, and composes by taking unions
of disjoint sets of actual source edges. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees Mesh.Subdivision Mesh.EarCount RigidApex Stations
open scoped Classical
variable {E V F X H Z : Type*}

def Flow (g : E→V×V) (u v : V) (s : Finset E) (p : ZMod 2) : Prop :=
  ∀ c, moment g s c=p*(c u+c v)

structure OpenTransfer (g : E→V×V) (u v : V) (h : F→X×X) (x y : X) where
  group : E→Finset F
  nonempty : ∀e,(group e).Nonempty
  disjoint : ∀e f,e≠f → Disjoint (group e) (group f)
  forward : ∀s p,Flow g u v s p → Flow h x y (s.biUnion group) p
  backward : ∀s t p,t⊆s.biUnion group → Flow h x y t p →
    ∃ z⊆s,t=z.biUnion group ∧ Flow g u v z p

variable {g : E→V×V} {u v : V} {h : F→X×X} {x y : X} {k : H→Z×Z} {a b : Z}
namespace OpenTransfer
variable (L : OpenTransfer g u v h x y)

theorem circuits (s : Finset E) (cs : Circuit g s) : Circuit h (s.biUnion L.group) := by
  have zero {s : Finset E} : Flow g u v s 0 ↔ Circulation g s := by simp [Flow,Circulation]
  have zero' {t : Finset F} : Flow h x y t 0 ↔ Circulation h t := by simp [Flow,Circulation]
  refine ⟨?_, zero'.mp (L.forward _ 0 (zero.mpr cs.2.1)),?_⟩
  · obtain ⟨e,he⟩ := cs.1
    obtain ⟨f,hf⟩ := L.nonempty e
    exact ⟨f,mem_biUnion.mpr ⟨e,he,hf⟩⟩
  · intro t sub ev
    obtain ⟨z,zs,eq,flow⟩ := L.backward s t 0 sub (zero'.mpr ev)
    rcases cs.2.2 _ zs (zero.mp flow) with rfl|rfl <;> simp [eq]

theorem paths [Fintype F] [Fintype X] [DecidableEq X] [Fintype E] [Fintype V] [DecidableEq V]
    (uv : u≠v) (xy : x≠y) (s : Finset E) (path : PathSet g u v s) : PathSet h x y (s.biUnion L.group) := by
  obtain ⟨bound,free⟩ := path_parity g uv path
  apply terminal_path_of_boundary h xy
  · simpa [Flow] using L.forward s 1 (by simpa [Flow] using bound)
  · intro t sub even
    obtain ⟨z,zs,eq,zero⟩ := L.backward s t 0 sub (by simpa [Flow,Circulation] using even)
    simp [eq,free _ zs (by simpa [Flow,Circulation] using zero)]

def trans (M : OpenTransfer h x y k a b) : OpenTransfer g u v k a b where
  group e := (L.group e).biUnion M.group
  nonempty e := by
    obtain ⟨f,hf⟩ := L.nonempty e
    obtain ⟨j,hj⟩ := M.nonempty f
    exact ⟨j,mem_biUnion.mpr ⟨f,hf,hj⟩⟩
  disjoint e f ne := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,iz⟩ := mem_biUnion.mp hz
    obtain ⟨j,hj,jz⟩ := mem_biUnion.mp hz'
    have ij : i≠j := by rintro rfl; exact disjoint_left.mp (L.disjoint _ _ ne) hi hj
    exact disjoint_left.mp (M.disjoint _ _ ij) iz jz
  forward s p flow := by
    simpa only [biUnion_biUnion] using M.forward _ p (L.forward s p flow)
  backward s t p sub flow := by
    obtain ⟨z,zs,eq,mid⟩ := M.backward (s.biUnion L.group) t p (by simpa only [biUnion_biUnion] using sub) flow
    obtain ⟨r,rs,code,val⟩ := L.backward s z p zs mid
    exact ⟨r,rs,by simpa only [code,biUnion_biUnion] using eq,val⟩

end OpenTransfer
end DistinctCycleLengths.Structure
