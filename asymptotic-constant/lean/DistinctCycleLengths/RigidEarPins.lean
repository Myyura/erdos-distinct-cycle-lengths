module
public import DistinctCycleLengths.RigidBGEars

/-! Selecting precisely the internal ear endpoints to become new branch
vertices. They cannot belong to the same parallel class. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.LinkModel.Ear
open Finset SimpleGraph Mesh.Subdivision TwoTrees
open scoped Classical
variable {F : Skeleton} {M : LinkModel F} (E : M.Ear)

def atTip (t : M.Node) := E.src=t ∨ E.dst=t

theorem exclusive {i k : M.links} {j : Fin (M.inner i)} {l : Fin (M.inner k)}
    (s : E.src=.inr ⟨i,j⟩) (t : E.dst=.inr ⟨k,l⟩) : M.label i≠M.label k := by
  have free := E.legal.2.2 k l t
  rw [s] at free;exact free

theorem private_tip_unique {i k : M.links} {j : Fin (M.inner i)} {l : Fin (M.inner k)}
    (x : E.atTip (.inr ⟨i,j⟩)) (y : E.atTip (.inr ⟨k,l⟩)) (eq : M.label i=M.label k) :
    (⟨i,j⟩ : (a : M.links) × Fin (M.inner a))=⟨k,l⟩ := by
  rcases x with h|h <;> rcases y with k|k
  · exact Sum.inr.inj (h.symm.trans k)
  · exact (E.exclusive h k eq).elim
  · exact (E.exclusive k h eq.symm).elim
  · exact Sum.inr.inj (h.symm.trans k)

def pins : Pins M.inner where
  selected := {i | ∃ j,E.atTip (.inr ⟨i,j⟩)}
  index p := p.property.choose

theorem pin_tip (p : E.pins.Pos) : E.atTip (.inr ⟨p.val,E.pins.index p⟩) := p.property.choose_spec

def location (t : M.Node) (tip : E.atTip t) : M.verts ⊕ E.pins.Pos := match t with
  | .inl v => .inl v
  | .inr ⟨i,j⟩ => .inr ⟨i,⟨j,tip⟩⟩

theorem recover_location (t : M.Node) (tip : E.atTip t) : E.pins.priorNode (.inl (E.location t tip))=t := by
  rcases t with v|⟨i,j⟩
  · rfl
  · let p : E.pins.Pos := ⟨i,⟨j,tip⟩⟩
    exact congrArg Sum.inr (E.private_tip_unique (E.pin_tip p) tip rfl)

abbrev srcVertex := E.location E.src (Or.inl rfl)
abbrev dstVertex := E.location E.dst (Or.inr rfl)

theorem src_ne_dst : E.srcVertex≠E.dstVertex := by
  intro eq
  exact E.legal.1 ((E.recover_location E.src _).symm.trans
    ((congrArg (fun x => E.pins.priorNode (.inl x)) eq).trans (E.recover_location E.dst _)))

def pinLabel : E.pins.Pos ↪ (underlying M.graph).edgeSet where
  toFun p := ⟨M.label p.val,M.noloop _,p.val,Or.inl rfl⟩
  inj' := fun x y h => Subtype.ext (congrArg Sigma.fst
    (E.private_tip_unique (E.pin_tip x) (E.pin_tip y) (congrArg Subtype.val h)))

theorem third_at_pin (u : E.pins.Pos) :
    (∃ v,v∉(E.pinLabel u).val ∧
      ((E.srcVertex=.inr u ∧ E.dstVertex=.inl v) ∨ (E.dstVertex=.inr u ∧ E.srcVertex=.inl v))) ∨
    (∃ t,t≠u ∧
      ((E.srcVertex=.inr u ∧ E.dstVertex=.inr t) ∨ (E.dstVertex=.inr u ∧ E.srcVertex=.inr t))) := by
  have aux (a b : M.Node) (ha : E.atTip a) (hb : E.atTip b)
      (f : a=.inr ⟨u.val,E.pins.index u⟩) (away : M.away (M.label u.val) b) :
      (∃ v,v∉(E.pinLabel u).val ∧ E.location a ha=.inr u ∧ E.location b hb=.inl v) ∨
      (∃ t,t≠u ∧ E.location a ha=.inr u ∧ E.location b hb=.inr t) := by
    subst a
    have equal : E.location (.inr ⟨u.val,E.pins.index u⟩) ha=.inr u := rfl
    rcases b with v|⟨i,j⟩
    · exact Or.inl ⟨v,away,equal,rfl⟩
    · let t : E.pins.Pos := ⟨i,⟨j,hb⟩⟩
      exact Or.inr ⟨t,fun eq => away (congrArg M.label (congrArg Subtype.val eq)),equal,rfl⟩
  rcases E.pin_tip u with src|dst
  · rcases aux _ _ (Or.inl rfl) (Or.inr rfl) src (E.legal.2.1 _ _ src) with h|h
    · obtain ⟨v,h,l,r⟩ := h;exact Or.inl ⟨v,h,Or.inl ⟨l,r⟩⟩
    · obtain ⟨v,h,l,r⟩ := h;exact Or.inr ⟨v,h,Or.inl ⟨l,r⟩⟩
  · rcases aux _ _ (Or.inr rfl) (Or.inl rfl) dst (E.legal.2.2 _ _ dst) with h|h
    · obtain ⟨v,h,l,r⟩ := h;exact Or.inl ⟨v,h,Or.inr ⟨l,r⟩⟩
    · obtain ⟨v,h,l,r⟩ := h;exact Or.inr ⟨v,h,Or.inr ⟨l,r⟩⟩

end DistinctCycleLengths.RigidApex.LinkModel.Ear
