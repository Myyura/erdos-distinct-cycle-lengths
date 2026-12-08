module
public import DistinctCycleLengths.V2KernelThreeEdgeDeletion

/-! Distinguishing two surviving physical edge coordinates in a
marked deletion. The restoring chain is an actual walk in the graph
with all three edges removed. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem moment_xor {E V : Type} [DecidableEq E] [Fintype E] (g : E → V × V)
    (S T : Finset E) (f : V → ZMod 2) :
    moment g (S ∆ T) f=moment g S f+moment g T f := by
  have mask (R : Finset E) : moment g R f = ∑ e, chi R e*(f (g e).1+f (g e).2) := by
    unfold moment
    simp only [chi,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [mask,global_coordinate _ S T,add_mul,sum_add_distrib]

variable {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]

theorem deleted_walk_moment (F : Finset (Sym2 X)) {v w : X} (p : (H.deleteEdges (↑F)).Walk v w) :
    ∃ S : Finset H.edgeSet,(∀ e∈S,e.val∉F) ∧ ∀ f : X → ZMod 2,moment (ends H) S f=f v+f w := by
  have two (a : ZMod 2) : a+a=0 := by decide +revert
  induction p with
  | nil => exact ⟨∅,by simp,by simp [moment,two]⟩
  | @cons v t w vt q ih =>
    obtain ⟨S,kept,bound⟩ := ih
    let e : H.edgeSet := ⟨s(v,t),(deleteEdges_adj.mp vt).1⟩
    have safe : e.val∉F := (deleteEdges_adj.mp vt).2
    refine ⟨{e} ∆ S,?_,?_⟩
    · intro x hx
      rcases mem_symmDiff.mp hx with a|b
      · exact (mem_singleton.mp a.1) ▸ safe
      · exact kept _ b.1
    · intro f
      have endpoints : f (ends H e).1+f (ends H e).2=f v+f t := by
        have eq : s((ends H e).1,(ends H e).2)=s(v,t) := e.val.out_eq
        rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
        · rw [a,b]
        · rw [a,b];abel
      rw [moment_xor,bound]
      simp only [moment,sum_singleton,endpoints]
      rw [show f v+f t+(f t+f w)=f v+(f t+f t)+f w by abel,two,add_zero]

theorem distinguishing_circulation (rigid : VertexConnectivity H 3) (no : ThreeCut.NoThreeCut H)
    (d f g : H.edgeSet) (fd : f≠d) (fg : f≠g)
    (nonstar : ∀ v : X,∃ h∈({d.val,f.val,g.val} : Finset (Sym2 X)),v∉h) :
    ∃ S : Finset H.edgeSet,Circulation (ends H) S ∧ d∉S ∧ f∈S ∧ g∉S := by
  let F : Finset (Sym2 X) := {d.val,f.val,g.val}
  have size : F.card≤3 := by
    apply (card_insert_le _ _).trans
    have := card_insert_le f.val ({g.val} : Finset (Sym2 X))
    simp only [card_singleton] at this
    omega
  obtain ⟨p⟩ := nonstar_deletion_connected H rigid no F size nonstar (ends H f).1 (ends H f).2
  obtain ⟨S,kept,path⟩ := deleted_walk_moment H F p
  have df : d∉S := fun h => kept d h (by simp [F])
  have ff : f∉S := fun h => kept f h (by simp [F])
  have gf : g∉S := fun h => kept g h (by simp [F])
  refine ⟨{f} ∆ S,?_,by simp [mem_symmDiff,df,Ne.symm fd],by simp [mem_symmDiff,ff],
    by simp [mem_symmDiff,gf,Ne.symm fg]⟩
  intro h
  rw [moment_xor,path]
  simp only [moment,sum_singleton]
  exact (by decide +revert : ∀ a : ZMod 2,a+a=0) _

end
end DistinctCycleLengths.V2.TwoState.Hull
