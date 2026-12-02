module
public import DistinctCycleLengths.StructureSpineWedge

/-! Transfer through a genuine parallel node. The direction in which
each child meets the two shared poles is immaterial over the binary field. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees RigidApex Mesh.EarCount NetworkBudget
open scoped Classical
local instance (priority := 3000) parallelTransferDecEq {ι : Type*} {K : ι→Type*} : DecidableEq (Private K) := Classical.decEq _
variable {I : Type} {V : Type*} [Fintype I] {B W : I→Type*} [∀i,Fintype (B i)]
variable {g : I→V×V} {u v : V}

theorem parallel_flow (N : (i:I)→B i→External (W i)×External (W i)) (ne : u≠v)
    (poles : ∀i,SameEnds (g i) (u,v)) (s : Finset (Private B)) (p : ZMod 2) :
    Flow (expand g N) (.inl u) (.inl v) s p ↔
    (∀ i,Flow (N i) (.inl false) (.inl true) (privateFiber s i) (coefficient N s i)) ∧
    ∑ i,coefficient N s i=p := by
  rw [expansion_flow_iff]
  apply and_congr_right
  intro _
  have ends (c : V→ZMod 2) (i) : c (g i).1+c (g i).2=c u+c v := by
    rcases poles i with h|h <;> simp [h,add_comm]
  simp_rw [ends,←sum_mul]
  constructor
  · intro h
    simpa [ne.symm] using h (fun x => if x=u then 1 else 0)
  · intro h _; rw [h]

theorem parallel_changes (N : (i:I)→B i→External (W i)×External (W i)) (ne : u≠v)
    (poles : ∀i,SameEnds (g i) (u,v)) (s : Finset (Private B)) (p : ZMod 2) :
    Flow (expand (StationSpine.parallelPoles (J:=I)) N) (.inl false) (.inl true) s p ↔
    Flow (expand g N) (.inl u) (.inl v) s p :=
  (parallel_flow N Bool.false_ne_true (fun _ => Or.inl rfl) s p).trans (parallel_flow N ne poles s p).symm

def parallelNode (N : (i:I)→B i→External (W i)×External (W i)) (ne : u≠v)
    (poles : ∀i,SameEnds (g i) (u,v)) :
    OpenTransfer (expand (StationSpine.parallelPoles (J:=I)) N) (.inl false) (.inl true)
      (expand g N) (.inl u) (.inl v) := by
  let gr (e : Private B) : Finset (Private B) := {e}
  have same (s : Finset (Private B)) : s.biUnion gr=s := by ext; simp [gr]
  refine ⟨gr,fun _ => singleton_nonempty _,fun _ _ ne => by simpa [gr],?_,?_⟩
  · intro s p h; exact (congrArg (fun a => Flow (expand g N) (.inl u) (.inl v) a p) (same s)).mpr ((parallel_changes N ne poles s p).mp h)
  · intro s t p sub h
    exact ⟨t,(same s ▸ sub), (same t).symm,(parallel_changes N ne poles _ _).mpr h⟩

variable {I P : Type} [Fintype I] (N : P→Network) (S : I→StationSpine (P:=P))
variable {d n : ℕ} (A : Fin d→StationSpine (P:=P))
variable (C : Fin d→Network) {base : Mesh.Edges d n} {left right : Fin n}

def StationSpine.parallel_transfer
    (each : ∀ i,OpenTransfer ((A i).asNetwork N) (.inl false) (.inl true) (C i).graph (.inl false) (.inl true))
    (ne : left≠right) (ends : ∀i,SameEnds (base i) (left,right)) :
    OpenTransfer ((wedge A).asNetwork N) (.inl false) (.inl true)
      (expand base (fun i => (C i).graph)) (.inl left) (.inl right) := by
  let w := (wedge A).networkIso N
  let k := wedgeIso N A
  let iso := w.symm.trans k
  let l := iso.embedding.openTransfer (.inl false) (.inl true)
  have f : iso.vertex (.inl false)=.inl false := rfl
  have h : iso.vertex (.inl true)=.inl true := rfl
  change OpenTransfer _ _ _ _ (iso.vertex (.inl false)) (iso.vertex (.inl true)) at l
  exact ((l.retarget f h).trans (OpenTransfer.expand parallelPoles _ _ each false true)).trans (parallelNode _ ne ends)

end DistinctCycleLengths.Structure
