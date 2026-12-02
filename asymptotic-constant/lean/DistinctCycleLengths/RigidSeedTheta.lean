module
public import DistinctCycleLengths.RigidSeedTripod

/-! Adding the three edges from the deleted pole to the terminals of the
tripod gives three internally vertex-disjoint paths containing the marked edge. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.MarkedTripod
open SimpleGraph Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {mark : F.Edge} (T : MarkedTripod F mark)

abbrev d (i : SeedArm) := (T.tree.arm i).length
def poles (_ : SeedArm) : Bool × Bool := (false,true)

def along (i : SeedArm) : Fin (T.d i+1+1) ↪ Fin F.n where
  toFun := Fin.cases T.pole (fun j => ((T.tree.arm i).getVert j.val).val)
  inj' := by
    intro j k h
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact (((T.tree.arm i).getVert k.val).property h.symm).elim
    | succ j =>
      cases k using Fin.cases with
      | zero => exact (((T.tree.arm i).getVert j.val).property h).elim
      | succ k => exact congrArg Fin.succ (Fin.ext ((T.tree.path i).getVert_injOn
          (by change j.val≤T.d i;omega) (by change k.val≤T.d i;omega) (Subtype.ext h)))

theorem along_zero (i) : T.along i 0=T.pole := rfl
theorem along_succ (i) (j : Fin (T.d i+1)) :
    T.along i j.succ=((T.tree.arm i).getVert j.val).val := rfl
theorem along_last (i) : T.along i (Fin.last (T.d i+1))=T.tree.center.val := by
  exact congrArg Subtype.val (T.tree.arm i).getVert_length

def indexed (i : SeedArm) : Arc F.graph ∅ ∅ T.pole T.tree.center.val where
  inner := T.d i
  vertex := T.along i
  first := rfl
  last := T.along_last i
  steps j := by
    cases j using Fin.cases with
    | zero => simpa only [Fin.castSucc_zero,along_zero,along_succ,Fin.val_zero,Walk.getVert_zero] using T.adjacent i
    | succ j => exact (T.tree.arm i).adj_getVert_succ j.isLt
  privateNode _ := by simp
  newEdge _ := by simp

theorem meet_position {i j : SeedArm} (ne : i≠j) (p : Fin (T.d i+1+1)) (q : Fin (T.d j+1+1))
    (eq : T.along i p=T.along j q) : p=0 ∨ p=Fin.last (T.d i+1) := by
  cases p using Fin.cases with
  | zero => exact Or.inl rfl
  | succ p =>
    cases q using Fin.cases with
    | zero => exact (((T.tree.arm i).getVert p.val).property eq).elim
    | succ q =>
      have same : (T.tree.arm i).getVert p.val=(T.tree.arm j).getVert q.val := Subtype.ext eq
      have cen := T.tree.meet i j ne _ ((T.tree.arm i).getVert_mem_support p.val)
        (same ▸ (T.tree.arm j).getVert_mem_support q.val)
      exact Or.inr ((T.along i).injective ((congrArg Subtype.val cen).trans (T.along_last i).symm))

theorem at_most_one_short {i j : SeedArm} (hi : T.d i=0) (hj : T.d j=0) : i=j := by
  have e (k : SeedArm) (hk : T.d k=0) : T.feet k=T.tree.center := by
    exact (T.tree.arm k).getVert_zero.symm.trans ((congrArg (T.tree.arm k).getVert hk.symm).trans (T.tree.arm k).getVert_length)
  exact T.feet.injective ((e i hi).trans (e j hj).symm)

def edge : Seg T.d ↪ F.Edge where
  toFun s := (T.indexed s.1).edge s.2
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    by_cases ij : i=j
    · subst j;exact congrArg (fun t => (⟨i,t⟩ : Seg T.d)) ((T.indexed i).edge.injective h)
    · have a (i j : SeedArm) (ne : i≠j) (k : Fin (T.d i+1)) (l : Fin (T.d j+1))
          (e : (T.indexed i).edge k=(T.indexed j).edge l) : T.d i=0 := by
        have coords {p : Fin (T.d i+1+1)} {q : Fin (T.d j+1+1)} (eq : T.along i p=T.along j q) := T.meet_position ne p q eq
        obtain ⟨left,right⟩|⟨left,right⟩ := Sym2.eq_iff.mp (congrArg (fun z : F.Edge => z.val) e)
        all_goals
          have z := (coords left).resolve_right (Fin.castSucc_ne_last k)
          have t := (coords right).resolve_left (Fin.succ_ne_zero k)
          have u := congrArg Fin.val z
          have v := congrArg Fin.val t
          change k.val=0 at u
          change k.val+1=T.d i+1 at v
          omega
      exact (ij (T.at_most_one_short (a i j ij k l h) (a j i (Ne.symm ij) l k h.symm))).elim

def mid (i : SeedArm) (j : Fin (T.d i)) := T.along i j.succ.castSucc

private theorem mid_ne_poles (i : SeedArm) (j : Fin (T.d i)) :
    T.mid i j≠T.pole ∧ T.mid i j≠T.tree.center.val := by
  constructor
  · exact fun h => Fin.succ_ne_zero j.castSucc ((T.along i).injective (h.trans (T.along_zero i).symm))
  · exact fun h => Fin.castSucc_ne_last j.succ ((T.along i).injective (h.trans (T.along_last i).symm))

def vertex : Node Bool T.d ↪ Fin F.n where
  toFun | .inl false => T.pole | .inl true => T.tree.center.val | .inr ⟨i,j⟩ => T.mid i j
  inj' := by
    rintro ((_ | _) | ⟨i,k⟩) ((_ | _) | ⟨j,l⟩) h
    all_goals try first | rfl | exact (T.tree.center.property h).elim | exact (T.tree.center.property h.symm).elim |
      exact ((T.mid_ne_poles _ _).1 h).elim | exact ((T.mid_ne_poles _ _).2 h).elim |
      exact ((T.mid_ne_poles _ _).1 h.symm).elim | exact ((T.mid_ne_poles _ _).2 h.symm).elim
    by_cases ij : i=j
    · subst j
      have s := congrArg Fin.val ((T.along i).injective h)
      have kl : k=l := Fin.ext (by change k.val+1=l.val+1 at s;omega)
      rw [kl]
    · obtain z|z := T.meet_position ij k.succ.castSucc l.succ.castSucc h
      · exact (Fin.succ_ne_zero k.castSucc z).elim
      · exact (Fin.castSucc_ne_last k.succ z).elim

def drawing : Drawing F.graph poles T.d where
  vertex := T.vertex
  edge := T.edge
  incidence := by
    rintro ⟨i,k⟩
    have left : T.vertex (segments poles T.d ⟨i,k⟩).1=T.along i k.castSucc := by
      cases k using Fin.cases <;> rfl
    have right : T.vertex (segments poles T.d ⟨i,k⟩).2=T.along i k.succ := by
      cases k using Fin.lastCases with
      | cast j => simp only [segments,Fin.lastCases_castSucc];rfl
      | last => simp only [segments,Fin.lastCases_last];exact (T.along_last i).symm
    exact congrArg₂ Sym2.mk left right

theorem contains_mark : mark∈Set.range T.drawing.edge := by
  refine ⟨⟨none,0⟩,Subtype.ext ?_⟩
  change s(T.pole,((T.tree.arm none).getVert 0).val)=mark.val
  rw [Walk.getVert_zero];exact T.marked

end DistinctCycleLengths.RigidApex.MarkedTripod
