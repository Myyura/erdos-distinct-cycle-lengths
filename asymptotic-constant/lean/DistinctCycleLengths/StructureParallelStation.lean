module
public import DistinctCycleLengths.StructureParallelReroot
public import DistinctCycleLengths.StructureEmbeddedTree

/-! A parallel skeleton is a tree with stations on a single base
vertex. Reorientation exchanges the terminals of a private network
when the original labelled skeleton edge points toward that vertex. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision Stations
open scoped Classical
noncomputable section

def pointTree : PEmpty.{1}→Unit×Unit := nofun
theorem point_whole : Whole pointTree := ⟨⟨(),trivial⟩,fun _ _ x _ y _ => congrArg _ (Subsingleton.elim x y)⟩

theorem reverse_mark {E V : Type*} [Fintype E] [Fintype V] (g : E→V×V) (x y : V)
    (h : BiconnectedOn (markedClosure g x y) univ univ) : BiconnectedOn (markedClosure g y x) univ univ := by
  intro z
  refine ⟨(h z).1,?_⟩
  intro c agree
  apply (h z).2 c
  rintro (_|e) _ hp hq
  · exact (agree none (mem_univ _) hq hp).symm
  · exact agree (some e) (mem_univ _) hp hq

theorem path_order {E V : Type*} [Fintype E] [DecidableEq V] (g : E→V×V) (x y : V) :
    allPaths g x y=allPaths g y x := by
  ext s
  simp only [allPaths,mem_filter,mem_univ,true_and,PathSet]
  constructor <;> rintro ⟨c,p,q,b⟩ <;> exact ⟨c,q,p,fun w a e => b w e a⟩

namespace ParallelPresentation
variable {m n : ℕ} {G : Edges m n} (p : ParallelPresentation G)

def turn (i : p.J) : Bool ≃ Bool := if (p.poles i).1=false then Equiv.refl _ else Equiv.swap false true
def reorient (i : p.J) : External (p.W i) ≃ External (p.W i) := Equiv.sumCongr (p.turn i) (Equiv.refl _)
def aligned (i : p.J) (e : p.B i) := onEnds (p.reorient i) (p.net i e)
def alignedIso (i : p.J) : EndpointIso (p.net i) (p.aligned i) := ⟨Equiv.refl _,p.reorient i,fun _ => rfl⟩

theorem turn_ports (i) : p.turn i false=(p.poles i).1 ∧ p.turn i true=(p.poles i).2 := by
  have ne := p.polesNe i
  unfold turn; revert ne
  generalize p.poles i = z
  rcases z with ⟨a,b⟩; cases a <;> cases b <;> simp

theorem aligned_closed (i) : BiconnectedOn (markedClosure (p.aligned i) (.inl false) (.inl true)) univ univ := by
  have h := ((p.alignedIso i).mark (.inl false) (.inl true)).bi (p.closed i)
  change BiconnectedOn (markedClosure (p.aligned i) (.inl (p.turn i false)) (.inl (p.turn i true))) _ _ at h
  by_cases hi : (p.poles i).1=false
  · simpa [turn,hi] using h
  · apply reverse_mark
    simpa [turn,hi] using h

theorem aligned_paths (i) : (terminalPaths p.aligned i).card=(terminalPaths p.net i).card := by
  let T := p.alignedIso i
  have fw := NetworkBudget.path_iso_le T (.inl false) (.inl true)
  have bw := NetworkBudget.path_iso_le T.symm ((p.reorient i) (.inl false)) ((p.reorient i) (.inl true))
  change (allPaths _ ((p.reorient i) _) ((p.reorient i) _)).card≤(allPaths _ ((p.reorient i).symm ((p.reorient i) _)) ((p.reorient i).symm ((p.reorient i) _))).card at bw
  simp only [Equiv.symm_apply_apply] at bw
  have eq := le_antisymm bw fw
  change (allPaths (p.aligned i) (.inl (p.turn i false)) (.inl (p.turn i true))).card = _ at eq
  change (allPaths (p.aligned i) (.inl false) (.inl true)).card=(allPaths (p.net i) (.inl false) (.inl true)).card
  by_cases hi : (p.poles i).1=false
  · simpa [turn,hi] using eq
  · simp [turn,hi] at eq
    rw [path_order] at eq; exact eq

def asCollapsed : EndpointIso (collapsed pointTree (fun _ : p.J => ()) p.aligned) (expand p.poles p.net) where
  edge := { toFun := fun | .inl e => nomatch e | .inr e => e
            invFun := Sum.inr
            left_inv := by rintro (e|e); exact nomatch e; rfl
            right_inv := fun _ => rfl }
  vertex := Equiv.sumCongr
    (⟨fun | none => true | some _ => false,fun | true => none | false => some (),
      by rintro (_|⟨⟩) <;> rfl,by rintro (_|_) <;> rfl⟩ : Option Unit ≃ Bool) (Equiv.refl _)
  incidence := by
    let v : Option Unit→Bool := fun | none => true | some _ => false
    let f : OutV Unit p.W → Bool ⊕ Private p.W := Sum.map v id
    have ok (i) (z : External (p.W i)) : f (outPort (fun _ : p.J => ()) i (p.reorient i z)) = port p.poles i z := by
      rcases z with b|w
      · cases b
        · change f (outPort _ i (.inl (p.turn i false))) = _
          rw [(p.turn_ports i).1]; change _ = Sum.inl (p.poles i).1; cases (p.poles i).1 <;> rfl
        · change f (outPort _ i (.inl (p.turn i true))) = _
          rw [(p.turn_ports i).2]; change _ = Sum.inl (p.poles i).2; cases (p.poles i).2 <;> rfl
      · rfl
    rintro (e|⟨i,e⟩)
    · exact nomatch e
    · exact Prod.ext (ok i (p.net i e).1) (ok i (p.net i e).2)

end ParallelPresentation
end
end DistinctCycleLengths.Structure
