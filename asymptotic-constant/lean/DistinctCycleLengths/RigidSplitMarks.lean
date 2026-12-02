module
public import DistinctCycleLengths.RigidSimpleSplit

/-! At an old vertex there is a unique fragment of each incident old
link after promotion. Fragments of one link always meet. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.Pins
open Mesh.Subdivision
open scoped Classical
variable {I V : Type*} {d : I → ℕ} (P : Pins d) (g : I → V × V)

def origin : P.Piece → I := Sum.elim id Subtype.val

theorem prior_origin (r : P.Piece) (k : Fin (P.size r+1)) :
    (P.priorEdge ⟨r,k⟩).1=P.origin r := by cases r <;> rfl

abbrev oldLabel (i : I) := s((g i).1,(g i).2)

def atVertex (i : I) (v : V) : P.Piece :=
  if h : i∈P.selected ∧ v=(g i).2 then .inr ⟨i,h.1⟩ else .inl i

theorem at_origin (i : I) (v : V) : P.origin (P.atVertex g i v)=i := by
  unfold atVertex;split <;> rfl

theorem at_touches (i : I) (v : V) (inOld : v∈oldLabel g i) : .inl v ∈ P.pair g (P.atVertex g i v) := by
  rcases Sym2.mem_iff.mp inOld with l|r
  · by_cases h : i∈P.selected ∧ v=(g i).2
    · unfold atVertex;rw [dite_eq_left h];exact Sym2.mem_iff.mpr (Or.inr (congrArg Sum.inl h.2))
    · simp only [atVertex,h,dite_false,pair,splitGraph,Sym2.mem_iff];exact Or.inl (congrArg Sum.inl l)
  · by_cases h : i∈P.selected
    · simp [atVertex,h,r,pair,splitGraph,Sym2.mem_iff]
    · simp [atVertex,h,r,pair,splitGraph,endpoint,Sym2.mem_iff]

theorem at_unique (nl : ∀ i,(g i).1≠(g i).2) (r : P.Piece) (v : V) (hit : .inl v∈P.pair g r) :
    r=P.atVertex g (P.origin r) v := by
  rcases r with i|p
  · change Sum.inl i=P.atVertex g i v
    have no : ¬(i∈P.selected ∧ v=(g i).2) := by
      rintro ⟨h,eq⟩
      have hv : v=(g i).1 := by simpa [pair,splitGraph,endpoint,h,Sym2.mem_iff] using hit
      exact nl i (hv.symm.trans eq)
    simp [atVertex,no]
  · change Sum.inr p=P.atVertex g p.val v
    have hv : v=(g p.val).2 := by simpa [pair,splitGraph,Sym2.mem_iff] using hit
    simp [atVertex,p.property,hv]

theorem fragment_meeting (r t : P.Piece) (eq : P.origin r=P.origin t) :
    ∃ v,v∈P.pair g r ∧ v∈P.pair g t := by
  rcases r with i|p <;> rcases t with j|q
  · change i=j at eq;subst j;exact ⟨_,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..⟩
  · change i=q.val at eq;subst i
    refine ⟨.inr q,?_,Sym2.mem_mk_left ..⟩
    simp [pair,splitGraph,endpoint,q.property,Sym2.mem_iff]
  · change p.val=j at eq;subst j
    refine ⟨.inr p,Sym2.mem_mk_left ..,?_⟩
    simp [pair,splitGraph,endpoint,p.property,Sym2.mem_iff]
  · have h : p=q := Subtype.ext eq;subst q;exact ⟨_,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..⟩

end DistinctCycleLengths.RigidApex.Pins
