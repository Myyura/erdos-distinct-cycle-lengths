module
public import DistinctCycleLengths.RigidBGConnectivity
public import DistinctCycleLengths.StructureGraphIso

/-! Promoting one internal vertex on any selected link to a branch vertex
does not change the subdivided graph. Front and rear links partition all
original segments and all unpromoted private vertices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Mesh.Subdivision TwoTrees Structure
open scoped Classical
variable {I V : Type*} {d : I → ℕ}

structure Pins (d : I → ℕ) where
  selected : Set I
  index : (p : selected) → Fin (d p.val)

namespace Pins
variable (P : Pins d)
abbrev Pos := P.selected
abbrev Piece := I ⊕ P.Pos

def front (i : I) := if h : i∈P.selected then (P.index ⟨i,h⟩).val else d i
def back (p : P.Pos) := d p.val-(P.index p).val-1
def size : P.Piece → ℕ := Sum.elim P.front P.back

theorem front_le (i : I) : P.front i ≤ d i := by
  unfold front
  split
  next h => exact (P.index ⟨i,h⟩).isLt.le
  next => rfl

def priorEdge : Seg P.size → Seg d
  | ⟨.inl i,t⟩ => ⟨i,⟨t.val,by have := P.front_le i;have lim : t.val < P.front i+1 := t.isLt;omega⟩⟩
  | ⟨.inr p,t⟩ => ⟨p.val,⟨(P.index p).val+1+t.val,by
      have lim : t.val<P.back p+1 := t.isLt
      have near := (P.index p).isLt
      unfold back at lim;omega⟩⟩

private theorem cross_index (p : P.Pos) {x y : ℕ} (hx : x<P.front p.val+1) :
    x≠(P.index p).val+1+y := by simp only [front,p.property,dite_true] at hx;change x<(P.index p).val+1 at hx;omega

theorem priorEdge_bijective : Function.Bijective P.priorEdge := by
  constructor
  · rintro ⟨(i|p),t⟩ ⟨(j|q),u⟩ eq
    · obtain rfl := congrArg Sigma.fst eq
      have hh := congrArg (fun z : Seg d => z.2.val) eq
      exact congrArg (fun k => (⟨Sum.inl i,k⟩ : Seg P.size)) (Fin.ext hh)
    · have a : i=q.val := congrArg Sigma.fst eq
      subst i
      exact (P.cross_index q t.isLt (congrArg (fun z : Seg d => z.2.val) eq)).elim
    · have a : p.val=j := congrArg Sigma.fst eq
      subst j
      exact (P.cross_index p u.isLt (congrArg (fun z : Seg d => z.2.val) eq.symm)).elim
    · obtain rfl := Subtype.ext (congrArg Sigma.fst eq)
      have hh : (P.index p).val+1+t.val=(P.index p).val+1+u.val := congrArg (fun z : Seg d => z.2.val) eq
      exact congrArg (fun k => (⟨Sum.inr p,k⟩ : Seg P.size)) (Fin.ext (by omega))
  · rintro ⟨i,t⟩
    by_cases hit : i∈P.selected
    · let p : P.Pos := ⟨i,hit⟩
      by_cases left : t.val≤(P.index p).val
      · refine ⟨⟨.inl i,⟨t.val,?_⟩⟩,rfl⟩
        change t.val < P.front i+1
        simpa only [front,hit,dite_true] using Nat.lt_succ_of_le left
      · let u := t.val-((P.index p).val+1)
        have len : u<P.back p+1 := by
          have lim := t.isLt
          have pos := (P.index p).isLt
          change (P.index p).val<d i at pos
          dsimp [u,back,p];omega
        refine ⟨⟨.inr p,⟨u,len⟩⟩,?_⟩
        apply congrArg (Sigma.mk i);apply Fin.ext
        change (P.index p).val+1+u=t.val
        dsimp [u];omega
    · refine ⟨⟨.inl i,⟨t.val,?_⟩⟩,rfl⟩
      simpa [size,front,hit] using t.isLt

def priorNode : Node (V ⊕ P.Pos) P.size → Node V d
  | .inl (.inl v) => .inl v
  | .inl (.inr p) => .inr ⟨p.val,P.index p⟩
  | .inr ⟨.inl i,t⟩ => .inr ⟨i,⟨t.val,Nat.lt_of_lt_of_le t.isLt (P.front_le i)⟩⟩
  | .inr ⟨.inr p,t⟩ => .inr ⟨p.val,⟨(P.index p).val+1+t.val,by
      have lim : t.val<P.back p := t.isLt;have near := (P.index p).isLt;unfold back at lim;omega⟩⟩

private theorem left_lt (p : P.Pos) {t : Fin (P.front p.val)} :
    t.val<(P.index p).val := by simpa only [front,p.property,dite_true] using t.isLt

theorem priorNode_bijective : Function.Bijective (P.priorNode (V := V)) := by
  constructor
  · rintro ((v|p)|⟨(i|p),t⟩) ((w|q)|⟨(j|q),u⟩) eq <;>
      simp only [priorNode,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq ⊢
    all_goals try assumption
    · exact Subtype.ext (congrArg Sigma.fst eq)
    · obtain rfl : p.val=j := congrArg Sigma.fst eq
      have lim := P.left_lt (p := p) (t := u)
      have n := congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq
      change (P.index p).val=u.val at n;omega
    · obtain rfl := Subtype.ext (congrArg Sigma.fst eq)
      have n := congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq
      change (P.index p).val=(P.index p).val+1+u.val at n;omega
    · have a : i=q.val := congrArg Sigma.fst eq
      subst i
      have lim := P.left_lt (p := q) (t := t)
      have n := congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq
      change t.val=(P.index q).val at n;omega
    · obtain rfl := congrArg Sigma.fst eq
      exact congrArg (fun k => (⟨Sum.inl i,k⟩ : (e:P.Piece) × Fin (P.size e))) (Fin.ext (congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq))
    · have a : i=q.val := congrArg Sigma.fst eq
      subst i
      have lim := P.left_lt (p := q) (t := t)
      have n := congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq
      change t.val=(P.index q).val+1+u.val at n;omega
    · obtain rfl := Subtype.ext (congrArg Sigma.fst eq)
      have n := congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq
      change (P.index p).val+1+t.val=(P.index p).val at n;omega
    · have a : p.val=j := congrArg Sigma.fst eq
      subst j
      have lim := P.left_lt (p := p) (t := u)
      have n := congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq
      change (P.index p).val+1+t.val=u.val at n;omega
    · obtain rfl := Subtype.ext (congrArg Sigma.fst eq)
      have n := congrArg (fun z : (a : I) × Fin (d a) => z.2.val) eq
      change (P.index p).val+1+t.val=(P.index p).val+1+u.val at n
      exact congrArg (fun k => (⟨Sum.inr p,k⟩ : (e:P.Piece) × Fin (P.size e))) (Fin.ext (by omega))
  · rintro (v|⟨i,t⟩)
    · exact ⟨.inl (.inl v),rfl⟩
    by_cases hit : i∈P.selected
    · let p : P.Pos := ⟨i,hit⟩
      rcases lt_trichotomy t.val (P.index p).val with l|l|l
      · exact ⟨.inr ⟨.inl i,⟨t.val,by simpa only [size,Sum.elim_inl,front,hit,dite_true] using l⟩⟩,rfl⟩
      · exact ⟨.inl (.inr p),congrArg (fun a => Sum.inr (Sigma.mk i a)) (Fin.ext l.symm)⟩
      · let u := t.val-((P.index p).val+1)
        have len : u<P.back p := by
          have lim := t.isLt;have pos := (P.index p).isLt
          change (P.index p).val<d i at pos
          change t.val-((P.index p).val+1)<d i-(P.index p).val-1;omega
        refine ⟨.inr ⟨.inr p,⟨u,len⟩⟩,?_⟩
        apply congrArg Sum.inr;apply congrArg (Sigma.mk i);apply Fin.ext
        change (P.index p).val+1+u=t.val;dsimp [u];omega
    · exact ⟨.inr ⟨.inl i,⟨t.val,by simp [size,front,hit]⟩⟩,rfl⟩

end Pins
end DistinctCycleLengths.RigidApex
