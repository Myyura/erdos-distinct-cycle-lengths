module
public import DistinctCycleLengths.RigidCoreLabels

/-! Promoting an internal point on each selected link preserves a simple
core. An open BG ear is also simple unless it joins two already adjacent
old branch vertices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Mesh.Subdivision
open scoped Classical
namespace Pins
variable {I V : Type*} {d : I → ℕ} (P : Pins d) (g : I → V × V)

abbrev pair (z : P.Piece) := s((P.splitGraph g z).1,(P.splitGraph g z).2)

theorem split_simple (nl : ∀ i,(g i).1≠(g i).2)
    (simple : Function.Injective (fun i => s((g i).1,(g i).2))) : Function.Injective (P.pair g) := by
  have left_right (i : I) (q : P.Pos) : P.pair g (.inl i)≠P.pair g (.inr q) := by
    intro eq
    by_cases hi : i∈P.selected
    · obtain ⟨bad,_⟩|⟨ends,pins⟩ := Sym2.eq_iff.mp eq
      · exact Sum.inl_ne_inr bad
      · have id : (⟨i,hi⟩ : P.Pos)=q := by
          apply Sum.inr.inj;simpa only [splitGraph,endpoint,hi,dite_true] using pins
        have ij : i=q.val := congrArg Subtype.val id
        exact nl i ((Sum.inl.inj ends).trans (congrArg (fun j => (g j).2) ij.symm))
    · obtain ⟨bad,_⟩|⟨_,bad⟩ := Sym2.eq_iff.mp eq
      · exact Sum.inl_ne_inr bad
      · simp [splitGraph,endpoint,hi] at bad
  rintro (i|p) (j|q) eq
  · by_cases hi : i∈P.selected <;> by_cases hj : j∈P.selected
    · obtain ⟨_,pins⟩|⟨bad,_⟩ := Sym2.eq_iff.mp eq
      · have id : (⟨i,hi⟩ : P.Pos)=⟨j,hj⟩ := by
          apply Sum.inr.inj;simpa only [splitGraph,endpoint,hi,hj,dite_true] using pins
        exact congrArg Sum.inl (congrArg Subtype.val id)
      · simp [splitGraph,endpoint,hj] at bad
    · obtain ⟨_,bad⟩|⟨_,bad⟩ := Sym2.eq_iff.mp eq <;> simp [splitGraph,endpoint,hi,hj] at bad
    · obtain ⟨_,bad⟩|⟨bad,_⟩ := Sym2.eq_iff.mp eq <;> simp [splitGraph,endpoint,hi,hj] at bad
    · apply congrArg Sum.inl;apply simple
      apply (Sym2.map.injective (Sum.inl_injective (α := V) (β := P.Pos)))
      simpa only [pair,splitGraph,endpoint,hi,hj,dite_false,Sym2.map_mk] using eq
  · exact (left_right _ _ eq).elim
  · exact (left_right _ _ eq.symm).elim
  · obtain ⟨pins,_⟩|⟨bad,_⟩ := Sym2.eq_iff.mp eq
    · exact congrArg Sum.inr (Sum.inr.inj pins)
    · exact (Sum.inr_ne_inl bad).elim

end Pins
namespace LinkModel.Ear
variable {F : Skeleton} {M : LinkModel F} (E : M.Ear)

theorem unlinked_pin (v : M.verts) (p : E.pins.Pos) (near : v∈M.label p.val) :
    ¬ ((E.srcVertex=.inl v ∧ E.dstVertex=.inr p) ∨ (E.dstVertex=.inl v ∧ E.srcVertex=.inr p)) := by
  have src := E.recover_location E.src (Or.inl rfl)
  have dst := E.recover_location E.dst (Or.inr rfl)
  change E.pins.priorNode (.inl E.srcVertex)=E.src at src
  change E.pins.priorNode (.inl E.dstVertex)=E.dst at dst
  rintro (⟨l,r⟩|⟨l,r⟩)
  · rw [l] at src;rw [r] at dst
    have away := E.legal.2.2 p.val (E.pins.index p) dst.symm
    rw [←src] at away;exact away near
  · rw [l] at dst;rw [r] at src
    have away := E.legal.2.1 p.val (E.pins.index p) src.symm
    rw [←dst] at away;exact away near

def BranchSafe : Prop := ∀ a b,E.srcVertex=.inl a → E.dstVertex=.inl b → ∀ i,s(a,b)≠M.label i

theorem simple (prior : M.Simple) (safe : E.BranchSafe) : E.extended.Simple := by
  have diff (t : E.pins.Piece) : s(E.srcVertex,E.dstVertex)≠E.pins.pair M.graph t := by
    rcases t with i|p
    · by_cases hi : i∈E.pins.selected
      · let p : E.pins.Pos := ⟨i,hi⟩
        have eq : E.pins.pair M.graph (.inl i)=s(.inl (M.graph i).1,.inr p) := by
          simp [Pins.pair,Pins.splitGraph,Pins.endpoint,hi,p]
        rw [eq];intro h
        rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
        · exact E.unlinked_pin _ p (Sym2.mem_mk_left ..) (Or.inl ⟨a,b⟩)
        · exact E.unlinked_pin _ p (Sym2.mem_mk_left ..) (Or.inr ⟨b,a⟩)
      · have eq : E.pins.pair M.graph (.inl i)=s(.inl (M.graph i).1,.inl (M.graph i).2) := by
          simp [Pins.pair,Pins.splitGraph,Pins.endpoint,hi]
        rw [eq];intro h
        rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
        · exact safe _ _ a b i rfl
        · exact safe _ _ a b i Sym2.eq_swap
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
      · exact E.unlinked_pin _ p (Sym2.mem_mk_right ..) (Or.inr ⟨b,a⟩)
      · exact E.unlinked_pin _ p (Sym2.mem_mk_right ..) (Or.inl ⟨a,b⟩)
  intro i j h
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · exact (diff j h).elim
  · exact (diff i h.symm).elim
  · exact congrArg some (E.pins.split_simple M.graph M.noloop prior h)

end LinkModel.Ear
end DistinctCycleLengths.RigidApex
