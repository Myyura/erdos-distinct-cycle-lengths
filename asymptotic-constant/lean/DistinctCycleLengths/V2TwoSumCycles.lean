module
public import DistinctCycleLengths.V2TwoSumCirculation

/-! Cycle assembly, including the recovery of the two old real edge sets,
on the actual edge labels in a node of the two-sum decomposition. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoSum
open Finset Structure Mesh.EarCount
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {G : E → V × V} (D : PhysicalSplit G)

theorem mem_left (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges) (e : ↥D.left.edges) :
    e.val ∈ splice D L R ↔ e ∈ L := by
  rw [splice,mem_union]
  constructor
  · rintro (a|b)
    · obtain ⟨z,hz,eq⟩ := mem_map.mp a
      exact (show z=e from Subtype.ext eq) ▸ hz
    · obtain ⟨z,_,eq⟩ := mem_map.mp b
      exact (disjoint_left.mp D.disjoint e.property (eq ▸ z.property)).elim
  · exact fun a => Or.inl (mem_map_of_mem _ a)

theorem mem_right (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges) (e : ↥D.right.edges) :
    e.val ∈ splice D L R ↔ e ∈ R := by
  rw [← splice_flip]
  exact mem_left D.flip R L e

theorem splice_subset {L l : Finset ↥D.left.edges} {R r : Finset ↥D.right.edges} :
    splice D l r ⊆ splice D L R ↔ l⊆L ∧ r⊆R := by
  constructor
  · intro s
    exact ⟨fun e t => (mem_left D L R e).mp (s ((mem_left D l r e).mpr t)),
      fun e t => (mem_right D L R e).mp (s ((mem_right D l r e).mpr t))⟩
  · rintro ⟨a,b⟩
    exact union_subset_union (map_subset_map.mpr a) (map_subset_map.mpr b)

theorem splice_inj {L l : Finset ↥D.left.edges} {R r : Finset ↥D.right.edges} :
    splice D l r = splice D L R ↔ l=L ∧ r=R := by
  constructor
  · intro e
    have a := (splice_subset D).mp e.le
    have b := (splice_subset D).mp e.ge
    exact ⟨subset_antisymm a.1 b.1,subset_antisymm a.2 b.2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem split_set (S : Finset E) : ∃ l r, S=splice D l r := by
  let l := univ.filter fun e : ↥D.left.edges => e.val∈S
  let r := univ.filter fun e : ↥D.right.edges => e.val∈S
  refine ⟨l,r,?_⟩
  ext e
  have inPart : e∈D.left.edges ∪ D.right.edges := D.edgeCover ▸ mem_univ _
  rcases mem_union.mp inPart with h|h
  · simpa [l] using (mem_left D l r ⟨e,h⟩).symm
  · simpa [r] using (mem_right D l r ⟨e,h⟩).symm

theorem splice_empty : splice D ∅ ∅ = ∅ := by simp [splice,phys]

private theorem marked_sub {A : Type*} {S T : Finset A} (sub : S⊆T) (p : Bool) :
    marked p S ⊆ marked true T := by
  intro e he
  cases e with
  | none => simp [marked]
  | some e =>
    have mem : e∈S := by cases p <;> simpa [marked] using he
    simpa [marked] using sub mem

private theorem marked_data {A : Type*} (S : Finset A) (p : Bool) :
    eraseNone (marked p S) = S ∧ (none ∈ marked p S ↔ p=true) := by
  cases p <;> simp [marked]

private theorem read_empty {A : Type*} {S : Finset A} {p : Bool} (h : marked p S=∅) :
    S=∅ ∧ p=false := by
  have a := (marked_data S p).1
  rw [h] at a
  refine ⟨by simpa using a.symm,?_⟩
  cases p
  · rfl
  · have i := (marked_data S true).2.mpr rfl
    simp [h] at i

private theorem read_full {A : Type*} {S T : Finset A} {p : Bool}
    (h : marked p S=marked true T) : S=T ∧ p=true := by
  have i := (marked_data T true).2.mpr rfl
  exact ⟨(marked_data S p).1.symm.trans ((congrArg eraseNone h).trans (marked_data T true).1),
    (marked_data S p).2.mp (h ▸ i)⟩

private theorem not_virtual_left : ¬ Circulation D.leftEnds (marked true ∅) := by
  intro h
  have e := h (fun z => if z.val=D.a then 1 else 0)
  simp [moment,marked,insertNone,PhysicalSplit.leftEnds,PhysicalSplit.port₁,PhysicalSplit.port₂,augment,D.distinct.symm] at e

private theorem empty_circulation {A W : Type*} (g : Option A → W × W) :
    Circulation g (marked false ∅) := by simp [Circulation,moment,marked]

private theorem through_nonempty (L : Finset ↥D.left.edges)
    (left : Circulation D.leftEnds (marked true L)) : L.Nonempty := by
  exact nonempty_iff_ne_empty.mpr fun eq => not_virtual_left D (eq ▸ left)

/-- Each pair of input cycles using the virtual edge gives one cycle on the
unaugmented graph. The two projections recover its inputs. -/
theorem through_circuit (L : Finset ↥D.left.edges) (R : Finset ↥D.right.edges)
    (left : Circuit D.leftEnds (marked true L)) (right : Circuit D.rightEnds (marked true R)) :
    Circuit G (splice D L R) := by
  obtain ⟨a,ha⟩ := through_nonempty D L left.2.1
  refine ⟨⟨a.val,(mem_left D L R a).mpr ha⟩,(splice_circulation D L R).mpr
    ⟨true,left.2.1,right.2.1⟩,?_⟩
  intro S sub ev
  obtain ⟨l,r,rfl⟩ := split_set D S
  obtain ⟨ls,rs⟩ := (splice_subset D).mp sub
  obtain ⟨p,le,re⟩ := (splice_circulation D l r).mp ev
  rcases left.2.2 _ (marked_sub ls p) le with z|f
  · obtain ⟨rfl,rfl⟩ := read_empty z
    rcases right.2.2 _ (marked_sub rs false) re with z|f
    · rw [(read_empty z).1,splice_empty]
      exact Or.inl rfl
    · have bad := (read_full f).2; contradiction
  · obtain ⟨rfl,rfl⟩ := read_full f
    rcases right.2.2 _ (marked_sub rs true) re with z|f
    · have bad := (read_empty z).2; contradiction
    · exact Or.inr ((splice_inj D).mpr ⟨rfl,(read_full f).1⟩)

/-- A cycle avoiding the virtual edge is copied unchanged on original edges. -/
theorem left_circuit (L : Finset ↥D.left.edges) (lc : Circuit D.leftEnds (marked false L)) :
    Circuit G (splice D L ∅) := by
  have ne : L.Nonempty := by simpa [marked] using lc.1
  obtain ⟨e,he⟩ := ne
  refine ⟨⟨e.val,(mem_left D L ∅ e).mpr he⟩,(splice_circulation D L ∅).mpr
    ⟨false,lc.2.1,empty_circulation _⟩,?_⟩
  intro S sub ev
  obtain ⟨l,r,rfl⟩ := split_set D S
  obtain ⟨ls,rs⟩ := (splice_subset D).mp sub
  have emp := subset_empty.mp rs
  subst r
  obtain ⟨p,le,re⟩ := (splice_circulation D l ∅).mp ev
  cases p with
  | true => exact (not_virtual_left D.flip re).elim
  | false =>
    have ms : marked false l ⊆ marked false L := by simpa [marked] using ls
    rcases lc.2.2 _ ms le with z|f
    · rw [(read_empty z).1,splice_empty]
      exact Or.inl rfl
    · have eq := (marked_data l false).1.symm.trans ((congrArg eraseNone f).trans (marked_data L false).1)
      exact Or.inr ((splice_inj D).mpr ⟨eq,rfl⟩)

theorem right_circuit (R : Finset ↥D.right.edges) (rc : Circuit D.rightEnds (marked false R)) :
    Circuit G (splice D ∅ R) := (splice_flip D ∅ R) ▸ left_circuit D.flip R rc

end
end DistinctCycleLengths.V2.TwoSum
