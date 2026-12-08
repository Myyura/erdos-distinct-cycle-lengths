module
public import DistinctCycleLengths.RigidSeedCross
public import DistinctCycleLengths.RigidBGRecovery

/-! Promoting the two crossbar endpoints of a theta gives precisely four
branch vertices, with every pair linked. This is a marked K₄ subdivision. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.MarkedTripod.Cross
open SimpleGraph Finset Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {mark : F.Edge} {T : MarkedTripod F mark} (C : T.Cross)

def pins : Pins T.d where
  selected := {t | t=C.i ∨ t=C.j}
  index p := if h : p.val=C.i then h.symm ▸ C.left else (p.property.resolve_left h).symm ▸ C.right

abbrev a : C.pins.Pos := ⟨C.i,Or.inl rfl⟩
abbrev b : C.pins.Pos := ⟨C.j,Or.inr rfl⟩

theorem a_ne_b : C.a ≠ C.b := fun eq => C.distinct (congrArg Subtype.val eq)
theorem pin_cases (p : C.pins.Pos) : p=C.a ∨ p=C.b :=
  p.property.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

def label : C.pins.Pos ≃ Bool where
  toFun p := if p=C.a then false else true
  invFun | false => C.a | true => C.b
  left_inv p := by rcases C.pin_cases p with h|h <;> subst p <;> simp [Ne.symm C.a_ne_b]
  right_inv p := by cases p <;> simp [Ne.symm C.a_ne_b]

abbrev graph := Drawing.withArc (C.pins.splitGraph poles) (.inr C.a) (.inr C.b)

theorem noloop (q) : (C.graph q).1≠(C.graph q).2 := by
  rcases q with _|(k|k)
  · exact Sum.inr_injective.ne C.a_ne_b
  · by_cases h : k∈C.pins.selected <;> simp [graph,Drawing.withArc,Pins.splitGraph,Pins.endpoint,poles,h]
  · exact Sum.inr_ne_inl

theorem complete (x y : Bool ⊕ C.pins.Pos) (ne : x≠y) : (underlying C.graph).Adj x y := by
  let K := underlying C.graph
  have spare : ( {C.i,C.j} : Finset SeedArm).card < (univ : Finset SeedArm).card := by
    have e := card_insert_le C.i ({C.j} : Finset SeedArm)
    rw [card_singleton] at e
    have n : (univ : Finset SeedArm).card=3 := by decide
    omega
  obtain ⟨k,_,outside⟩ := exists_mem_notMem_of_card_lt_card spare
  have unsplit : k∉C.pins.selected := by simpa [pins] using outside
  have base : K.Adj (.inl false) (.inl true) := by
    refine ⟨Sum.inl_injective.ne (by decide),some (.inl k),Or.inl ?_⟩
    simp [graph,Drawing.withArc,Pins.splitGraph,Pins.endpoint,poles,unsplit]
  have front (p : C.pins.Pos) : K.Adj (.inl false) (.inr p) := by
    refine ⟨Sum.inl_ne_inr,some (.inl p.val),Or.inl ?_⟩
    simp [graph,Drawing.withArc,Pins.splitGraph,Pins.endpoint,poles,p.property]
  have back (p : C.pins.Pos) : K.Adj (.inr p) (.inl true) := ⟨Sum.inr_ne_inl,some (.inr p),Or.inl rfl⟩
  have cross : K.Adj (.inr C.a) (.inr C.b) := ⟨Sum.inr_injective.ne C.a_ne_b,none,Or.inl rfl⟩
  rcases x with (_|_)|p <;> rcases y with (_|_)|q
  all_goals try first | exact (ne rfl).elim | exact base | exact base.symm | exact front q |
    exact (front p).symm | exact back p | exact (back q).symm
  rcases C.pin_cases p with h|h <;> subst p <;> rcases C.pin_cases q with h|h <;> subst q
  all_goals first | exact (ne rfl).elim | exact cross | exact cross.symm

theorem order : Fintype.card (Bool ⊕ C.pins.Pos)=4 := by
  rw [Fintype.card_sum,Fintype.card_congr C.label,Fintype.card_bool]

theorem rigid : VertexConnectivity (underlying C.graph) 3 := by
  refine ⟨by rw [C.order];decide,?_⟩
  intro r _ c adj x hx y hy
  by_cases eq : x=y
  · rw [eq]
  · exact adj x hx y hy (C.complete x y eq)

abbrev promoted := T.drawing.promote C.pins

def crossbar : Arc F.graph C.promoted.old C.promoted.used
    (C.promoted.vertex (.inl (.inr C.a))) (C.promoted.vertex (.inl (.inr C.b))) := by
  obtain ⟨v,e⟩ := T.drawing.promote_ranges C.pins
  have la : C.pins.index C.a=C.left := by simp [pins,a]
  have lb : C.pins.index C.b=C.right := by simp [pins,b,Ne.symm C.distinct]
  change Arc _ _ _ (T.vertex (.inr ⟨C.i,C.pins.index C.a⟩)) (T.vertex (.inr ⟨C.j,C.pins.index C.b⟩))
  rw [v,e,la,lb];exact C.arc

abbrev drawing := C.promoted.addArc (.inr C.a) (.inr C.b) C.crossbar

def model : LinkModel F where
  verts := Bool ⊕ C.pins.Pos
  links := Option C.pins.Piece
  graph := C.graph
  noloop := C.noloop
  rigid := C.rigid
  inner := Drawing.withLength C.pins.size C.crossbar.inner
  vertex := C.drawing.vertex
  edge := C.drawing.edge
  incidence := C.drawing.incidence

theorem includes_theta {f : F.Edge} (hf : f∈Set.range T.drawing.edge) : f∈Set.range C.model.edge := by
  apply C.promoted.addArc_contains
  obtain ⟨t,eq⟩ := hf
  obtain ⟨s,h⟩ := C.pins.priorEdge_bijective.2 t
  exact ⟨s,(congrArg T.drawing.edge h).trans eq⟩

theorem contains_mark : mark∈Set.range C.model.edge := C.includes_theta T.contains_mark

end DistinctCycleLengths.RigidApex.MarkedTripod.Cross
