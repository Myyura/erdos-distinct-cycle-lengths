module
public import DistinctCycleLengths.StructureTwoSumNetworks
public import DistinctCycleLengths.EvenCircuits
public import DistinctCycleLengths.V2TwoState

/-! Matching the virtual-edge parity on the two shores of an actual proper
two-vertex separation from the SPQR decomposition. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoSum
open Finset Structure Mesh.EarCount
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {G : E → V × V} (D : TwoSplit G)

def rightA : ↥D.right.verts := ⟨D.a,(mem_inter.mp (D.shared ▸ mem_insert_self ..)).2⟩
def rightB : ↥D.right.verts := ⟨D.b,(mem_inter.mp (D.shared ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩

def marked {A : Type*} (p : Bool) (S : Finset A) : Finset (Option A) :=
  if p then insertNone S else S.map Function.Embedding.some

def phys {P : Finset E} (s : Finset ↥P) : Finset E := s.map (Function.Embedding.subtype _)

def splice (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges) := phys L ∪ phys R

omit [Fintype E] [DecidableEq E] in
private theorem phys_sub {P : Finset E} (s : Finset ↥P) : phys s ⊆ P := by
  intro e he
  obtain ⟨z,_,rfl⟩ := mem_map.mp he
  exact z.property

theorem splice_flip (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges) :
    splice D.flip R L = splice D L R := union_comm ..

theorem splice_moment (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges) (c : V → ZMod 2) :
    moment G (splice D L R) c = moment D.left.ends L (c ∘ Subtype.val) +
      moment D.right.ends R (c ∘ Subtype.val) := by
  unfold moment splice
  rw [sum_union (D.disjoint.mono (phys_sub L) (phys_sub R))]
  simp only [phys,sum_map]
  rfl

private theorem marked_moment {A W : Type*} [DecidableEq A] (h : A → W × W) (a b : W)
    (S : Finset A) (p : Bool) (c : W → ZMod 2) :
    moment (RigidApex.markedClosure h a b) (marked p S) c =
      moment h S c + (if p then c a+c b else 0) := by
  cases p
  · simp [marked,moment,RigidApex.markedClosure]
  · simp [marked,moment,insertNone,RigidApex.markedClosure,add_comm]

private theorem binary_moment {A W : Type*} [DecidableEq W] (h : A → W × W)
    (S : Finset A) (a : W) (l r : ZMod 2) :
    moment h S (fun x => if x=a then l else r) =
      (l+r)*moment h S (fun x => if x=a then 1 else 0) := by
  simp only [moment,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases h₁ : (h e).1=a <;> by_cases h₂ : (h e).2=a <;>
    simp [h₁,h₂,ZModModule.add_self,add_comm]

private def parity {A W : Type*} [DecidableEq W] (h : A → W × W) (S : Finset A) (a : W) :=
  moment h S (fun x => if x=a then 1 else 0)

private theorem shore (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges)
    (parent : Circulation G (splice D L R)) (c : ↥D.left.verts → ZMod 2) :
    moment D.left.ends L c + (c D.port₁+c D.port₂)*parity D.right.ends R (rightA D) = 0 := by
  let f (z : V) := if h : z∈D.left.verts then c ⟨z,h⟩ else c D.port₂
  have fl : f ∘ Subtype.val = c := by
    funext z
    simp [f,z.property]
  have fr : f ∘ (Subtype.val : ↥D.right.verts → V) =
      (fun z => if z=rightA D then c D.port₁ else c D.port₂) := by
    funext z
    dsimp only [Function.comp_apply,f]
    by_cases hit : z.val ∈ D.left.verts
    · simp only [hit,dite_true]
      have common := mem_inter.mpr ⟨hit,z.property⟩
      rw [D.shared] at common
      rcases mem_insert.mp common with za|zb
      · have eq : z = rightA D := Subtype.ext za
        simp only [eq,ite_true]
        rfl
      · have B := mem_singleton.mp zb
        have ne : z ≠ rightA D := fun eq => D.distinct ((congrArg Subtype.val eq).symm.trans B)
        simp only [ne,ite_false]
        exact congrArg c (Subtype.ext B)
    · have ne : z ≠ rightA D := fun eq => hit ((congrArg Subtype.val eq).symm ▸ D.port₁.property)
      simp [hit,ne]
  have eq := parent f
  rw [splice_moment,fl,fr,binary_moment] at eq
  exact eq

private theorem parity_eq (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges)
    (parent : Circulation G (splice D L R)) :
    parity D.left.ends L D.port₁ = parity D.right.ends R (rightA D) := by
  have ne : D.port₂≠D.port₁ := fun eq => D.distinct.symm (congrArg Subtype.val eq)
  have eq := shore D L R parent (fun z => if z=D.port₁ then 1 else 0)
  simp only [ite_true,ne,ite_false,add_zero,one_mul] at eq
  change parity D.left.ends L D.port₁ + parity D.right.ends R (rightA D) = 0 at eq
  exact add_right_cancel (show parity D.left.ends L D.port₁ + parity D.right.ends R (rightA D) =
    parity D.right.ends R (rightA D) + parity D.right.ends R (rightA D) from eq.trans (ZModModule.add_self _).symm)

private theorem left_ends : D.leftEnds = RigidApex.markedClosure D.left.ends D.port₁ D.port₂ := by
  funext e
  cases e <;> rfl

private theorem right_ends : D.rightEnds = RigidApex.markedClosure D.right.ends (rightA D) (rightB D) := by
  funext e
  cases e <;> rfl

theorem splice_circulation (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges) :
    Circulation G (splice D L R) ↔ ∃ p : Bool, Circulation D.leftEnds (marked p L) ∧
      Circulation D.rightEnds (marked p R) := by
  constructor
  · intro parent
    let z := parity D.right.ends R (rightA D)
    have alt := (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) z
    have same := parity_eq D L R parent
    have l := shore D L R parent
    have r := shore D.flip R L ((splice_flip D L R).symm ▸ parent)
    change ∀ c, moment D.right.ends R c+(c (rightA D)+c (rightB D))*parity D.left.ends L D.port₁=0 at r
    rw [same] at r
    rcases alt with hz|hz
    · change parity D.right.ends R (rightA D) = 0 at hz
      refine ⟨false,fun c => ?_,fun c => ?_⟩
      · rw [left_ends,marked_moment]
        simpa only [hz,mul_zero,add_zero,Bool.false_eq_true,ite_false] using l c
      · rw [right_ends,marked_moment]
        simpa only [hz,mul_zero,add_zero,Bool.false_eq_true,ite_false] using r c
    · change parity D.right.ends R (rightA D) = 1 at hz
      refine ⟨true,fun c => ?_,fun c => ?_⟩
      · rw [left_ends,marked_moment]
        simpa only [hz,mul_one,ite_true] using l c
      · rw [right_ends,marked_moment]
        simpa only [hz,mul_one,ite_true] using r c
  · rintro ⟨p,left,right⟩ c
    have l := left (c ∘ Subtype.val)
    have r := right (c ∘ Subtype.val)
    rw [left_ends,marked_moment] at l
    rw [right_ends,marked_moment] at r
    rw [splice_moment]
    let t := if p then c D.a+c D.b else 0
    change moment D.left.ends L (c ∘ Subtype.val) + t=0 at l
    change moment D.right.ends R (c ∘ Subtype.val) + t=0 at r
    calc _ = (moment D.left.ends L (c ∘ Subtype.val) + moment D.right.ends R (c ∘ Subtype.val)) +
        (t+t) := by rw [ZModModule.add_self,add_zero]
         _ = (moment D.left.ends L (c ∘ Subtype.val)+t) + (moment D.right.ends R (c ∘ Subtype.val)+t) := by ac_rfl
         _ = 0 := by rw [l,r,add_zero]

end
end DistinctCycleLengths.V2.TwoSum
