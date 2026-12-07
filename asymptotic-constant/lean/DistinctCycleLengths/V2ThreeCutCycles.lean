module
public import DistinctCycleLengths.EvenCircuits
public import DistinctCycleLengths.V2TwoState

/-! Physical edge-labelled gluing at a cut of size three. Each cap endpoint
is replaced by the matching crossing edge. Binary circulations determine
the actual simple cycles, including when attachment vertices coincide. -/
@[expose] public section
namespace DistinctCycleLengths.V2.ThreeCut
open Finset
open Mesh.EarCount
open scoped Classical
noncomputable section

variable {E A V X P : Type*}

def cap (g : E → V × V) (u : P → V) : E ⊕ P → Option V × Option V
  | .inl e => (some (g e).1,some (g e).2)
  | .inr i => (some (u i),none)

def joined (g : E → V × V) (h : A → X × X) (u : P → V) (v : P → X) :
    (E ⊕ A) ⊕ P → (V ⊕ X) × (V ⊕ X)
  | .inl (.inl e) => (.inl (g e).1,.inl (g e).2)
  | .inl (.inr a) => (.inr (h a).1,.inr (h a).2)
  | .inr i => (.inl (u i),.inr (v i))

def splice (L : Finset E) (R : Finset A) (ports : Finset P) :=
  (L.disjSum R).disjSum ports

variable (g : E → V × V) (h : A → X × X) (u : P → V) (v : P → X)
variable (L : Finset E) (R : Finset A) (K : Finset P)

/-- The edge set at a cap is even precisely when its shore moments vanish
with the cap potential fixed to zero. Constants do not affect edge moments
over the field of two elements. -/
theorem cap_circulation :
    Circulation (cap g u) (L.disjSum K) ↔
      ∀ f : V → ZMod 2, moment g L f + ∑ i ∈ K, f (u i) = 0 := by
  constructor
  · intro even f
    simpa [moment,cap,sum_disjSum] using even (fun w => w.elim 0 f)
  · intro law c
    have eq := law (fun w => c (some w) + c none)
    have fixed (x y : V) : (c (some x)+c none)+(c (some y)+c none) =
        c (some x)+c (some y) := by
      calc _ = (c (some x)+c (some y))+(c none+c none) := by ac_rfl
           _ = _ := by simp [ZModModule.add_self]
    simpa only [moment,cap,sum_disjSum,fixed] using eq

/-- Both child circulations have exactly the same chosen crossing labels. -/
theorem circulation_iff :
    Circulation (joined g h u v) (splice L R K) ↔
      Circulation (cap g u) (L.disjSum K) ∧ Circulation (cap h v) (R.disjSum K) := by
  rw [cap_circulation,cap_circulation]
  constructor
  · intro e
    constructor
    · intro f
      simpa [moment,splice,joined,sum_disjSum] using e (Sum.elim f (fun _ => 0))
    · intro f
      simpa [moment,splice,joined,sum_disjSum] using e (Sum.elim (fun _ => 0) f)
  · rintro ⟨left,right⟩ c
    have eq := congrArg₂ (·+·) (left (c ∘ Sum.inl)) (right (c ∘ Sum.inr))
    simp only [moment,Function.comp_apply,add_zero] at eq
    simpa only [moment,splice,joined,sum_disjSum,sum_add_distrib,add_assoc,add_comm,add_left_comm] using eq

theorem ports_even (c : Circulation (cap g u) (L.disjSum K)) : Even K.card := by
  have parity := (cap_circulation g u L K).mp c (fun _ => 1)
  simpa [moment,ZModModule.add_self,ZMod.natCast_eq_zero_iff_even] using parity

private theorem eq_empty_of_disjSum_empty {s : Finset E} {k : Finset P}
    (e : s.disjSum k = ∅) : s=∅ ∧ k=∅ := by
  constructor
  · exact eq_empty_iff_forall_notMem.mpr fun a ha => by
      have h : Sum.inl a ∈ s.disjSum k := by simpa using ha
      simp [e] at h
  · exact eq_empty_iff_forall_notMem.mpr fun a ha => by
      have h : Sum.inr a ∈ s.disjSum k := by simpa using ha
      simp [e] at h

private theorem classify_subset (S : Finset ((E ⊕ A) ⊕ P)) :
    ∃ l r k, S=splice l r k :=
  ⟨S.toLeft.toLeft,S.toLeft.toRight,S.toRight,by simp [splice,toLeft_disjSum_toRight]⟩

/-- Taking two cap cycles which use the same nonempty ports always produces
one actual cycle after the cut is glued. -/
theorem splice_circuit (ports : K.Nonempty)
    (lc : Circuit (cap g u) (L.disjSum K)) (rc : Circuit (cap h v) (R.disjSum K)) :
    Circuit (joined g h u v) (splice L R K) := by
  have neK := ports.ne_empty
  obtain ⟨i,hi⟩ := ports
  refine ⟨⟨.inr i,by simpa [splice] using hi⟩,(circulation_iff ..).mpr ⟨lc.2.1,rc.2.1⟩,?_⟩
  rintro S sub ev
  obtain ⟨l,r,k,rfl⟩ := classify_subset S
  have sub' : (l ⊆ L ∧ r ⊆ R) ∧ k ⊆ K := by simpa only [splice,disjSum_subset,toLeft_disjSum,toRight_disjSum] using sub
  obtain ⟨el,er⟩ := (circulation_iff ..).mp ev
  rcases lc.2.2 _ (by simp [disjSum_subset,sub'.1.1,sub'.2]) el with nilL|fullL
  · obtain ⟨emptyL,emptyK⟩ := eq_empty_of_disjSum_empty nilL
    rcases rc.2.2 _ (by simp [disjSum_subset,sub'.1.2,sub'.2]) er with nilR|fullR
    · obtain ⟨emptyR,_⟩ := eq_empty_of_disjSum_empty nilR
      simp [splice,emptyL,emptyR,emptyK]
    · have z := (disjSum_inj.mp fullR).2
      exact (neK (z.symm.trans emptyK)).elim
  · obtain ⟨rfl,rfl⟩ := disjSum_inj.mp fullL
    rcases rc.2.2 _ (by simp [disjSum_subset,sub'.1.2]) er with nilR|fullR
    · exact (neK (eq_empty_of_disjSum_empty nilR).2).elim
    · rw [(disjSum_inj.mp fullR).1]
      exact Or.inr rfl

private theorem splice_left_empty : Circulation (cap g u) ((∅:Finset E).disjSum (∅:Finset P)) := by
  simp [Circulation,moment,cap]

/-- A cycle disjoint from the cap on either side remains a cycle. -/
theorem left_circuit (lc : Circuit (cap g u) (L.disjSum (∅:Finset P))) :
    Circuit (joined g h u v) (splice L (∅:Finset A) (∅:Finset P)) := by
  obtain ⟨e,he⟩ : L.Nonempty := by simpa using lc.1
  refine ⟨⟨.inl (.inl e),by simpa [splice] using he⟩,(circulation_iff ..).mpr
    ⟨lc.2.1,splice_left_empty h v⟩,?_⟩
  intro S sub ev
  obtain ⟨l,r,k,rfl⟩ := classify_subset S
  have sub' : (l ⊆ L ∧ r=∅) ∧ k=∅ := by simpa only [splice,disjSum_subset,toLeft_disjSum,toRight_disjSum,subset_empty] using sub
  obtain ⟨⟨sl,rfl⟩,rfl⟩ := sub'
  have el := ((circulation_iff ..).mp ev).1
  rcases lc.2.2 _ (by simp [sl]) el with z|f
  · simp [splice,(eq_empty_of_disjSum_empty z).1]
  · rw [(disjSum_inj.mp f).1]
    exact Or.inr rfl

theorem right_circuit (rc : Circuit (cap h v) (R.disjSum (∅:Finset P))) :
    Circuit (joined g h u v) (splice (∅:Finset E) R (∅:Finset P)) := by
  obtain ⟨e,he⟩ : R.Nonempty := by simpa using rc.1
  refine ⟨⟨.inl (.inr e),by simpa [splice] using he⟩,(circulation_iff ..).mpr
    ⟨splice_left_empty g u,rc.2.1⟩,?_⟩
  intro S sub ev
  obtain ⟨l,r,k,rfl⟩ := classify_subset S
  have sub' : (l=∅ ∧ r ⊆ R) ∧ k=∅ := by simpa only [splice,disjSum_subset,toLeft_disjSum,toRight_disjSum,subset_empty] using sub
  obtain ⟨⟨rfl,sr⟩,rfl⟩ := sub'
  have er := ((circulation_iff ..).mp ev).2
  rcases rc.2.2 _ (by simp [sr]) er with z|f
  · simp [splice,(eq_empty_of_disjSum_empty z).1]
  · rw [(disjSum_inj.mp f).1]
    exact Or.inr rfl

private theorem port_subset {K k : Finset (Fin 3)} (K₂ : K.card=2)
    (sub : k⊆K) (even : Even k.card) : k=∅ ∨ k=K := by
  by_cases empty : k=∅
  · exact Or.inl empty
  right
  apply eq_of_subset_of_card_le sub
  have positive := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨t,ht⟩ := even
  omega

theorem crossing_circuit_iff (u : Fin 3 → V) (v : Fin 3 → X) (K : Finset (Fin 3))
    (ports : K.Nonempty) :
    Circuit (joined g h u v) (splice L R K) ↔
      Circuit (cap g u) (L.disjSum K) ∧ Circuit (cap h v) (R.disjSum K) := by
  refine ⟨fun parent => ?_,fun ⟨l,r⟩ => splice_circuit g h u v L R K ports l r⟩
  obtain ⟨left,right⟩ := (circulation_iff ..).mp parent.2.1
  have count : K.card=2 := by
    have b := card_le_univ K
    simp only [Fintype.card_fin] at b
    have e := ports_even g u L K left
    obtain ⟨k,hk⟩ := e
    have p := ports.card_pos
    omega
  have test {l : Finset E} {r : Finset A} {k : Finset (Fin 3)}
      (il : l⊆L) (ir : r⊆R) (ik : k⊆K) (el : Circulation (cap g u) (l.disjSum k))
      (er : Circulation (cap h v) (r.disjSum k)) :
      (l=∅ ∧ r=∅ ∧ k=∅) ∨ (l=L ∧ r=R ∧ k=K) := by
    have sub : splice l r k ⊆ splice L R K := by
      simp only [splice,disjSum_subset,toLeft_disjSum,toRight_disjSum,il,ir,ik,and_self]
    rcases parent.2.2 _ sub ((circulation_iff ..).mpr ⟨el,er⟩) with z|f
    · have e := eq_empty_of_disjSum_empty z
      exact Or.inl ⟨(eq_empty_of_disjSum_empty e.1).1,(eq_empty_of_disjSum_empty e.1).2,e.2⟩
    · have e := disjSum_inj.mp f
      exact Or.inr ⟨(disjSum_inj.mp e.1).1,(disjSum_inj.mp e.1).2,e.2⟩
  obtain ⟨i,hi⟩ := ports
  constructor
  · refine ⟨⟨.inr i,by simpa using hi⟩,left,?_⟩
    intro T sub ev
    obtain ⟨l,k,rfl⟩ : ∃ (l : Finset E) (k : Finset (Fin 3)),T = l.disjSum k := ⟨_,_,T.toLeft_disjSum_toRight.symm⟩
    have inc : l ⊆ L ∧ k ⊆ K := by simpa only [disjSum_subset,toLeft_disjSum,toRight_disjSum] using sub
    rcases port_subset count inc.2 (ports_even g u l k ev) with rfl|rfl
    · rcases test inc.1 (empty_subset _) (empty_subset _) ev (splice_left_empty h v) with z|f
      · simp [z.1]
      · simp [← f.2.2] at hi
    · rcases test inc.1 (Finset.Subset.rfl) Finset.Subset.rfl ev right with z|f
      · simp [z.2.2] at hi
      · exact Or.inr (congrArg (·.disjSum k) f.1)
  · refine ⟨⟨.inr i,by simpa using hi⟩,right,?_⟩
    intro T sub ev
    obtain ⟨r,k,rfl⟩ : ∃ (r : Finset A) (k : Finset (Fin 3)),T = r.disjSum k := ⟨_,_,T.toLeft_disjSum_toRight.symm⟩
    have inc : r ⊆ R ∧ k ⊆ K := by simpa only [disjSum_subset,toLeft_disjSum,toRight_disjSum] using sub
    rcases port_subset count inc.2 (ports_even h v r k ev) with rfl|rfl
    · rcases test (empty_subset _) inc.1 (empty_subset _) (splice_left_empty g u) ev with z|f
      · simp [z.2.1]
      · simp [← f.2.2] at hi
    · rcases test (Finset.Subset.rfl) inc.1 Finset.Subset.rfl left ev with z|f
      · simp [z.2.2] at hi
      · exact Or.inr (congrArg (·.disjSum k) f.2.1)

/-- The correspondence is about the connected two-regular edge sets used by
the paper, and identifies every crossing cycle, with both projections unique. -/
theorem crossing_cycle_iff [Fintype E] [Fintype A] [Fintype V] [Fintype X]
    [DecidableEq V] [DecidableEq X] (u : Fin 3 → V) (v : Fin 3 → X) (K : Finset (Fin 3))
    (ports : K.Nonempty) :
    Mesh.Subdivision.Cycle (joined g h u v) (splice L R K) ↔
      Mesh.Subdivision.Cycle (cap g u) (L.disjSum K) ∧
      Mesh.Subdivision.Cycle (cap h v) (R.disjSum K) := by
  simp only [← abstract_circuit_iff]
  exact crossing_circuit_iff g h L R u v K ports

end
end DistinctCycleLengths.V2.ThreeCut
