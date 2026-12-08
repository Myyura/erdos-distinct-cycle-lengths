module
public import DistinctCycleLengths.RigidSeparatedPair

/-! Capping either side of a nontrivial three-edge cut of a 3-connected
simple graph produces a smaller, simple, 3-connected graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2.ThreeCut
open Finset RigidApex SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

def portVertex (x : ↥S) : Prop := ∃ y ∉ S,G.Adj x.val y

def capped : SimpleGraph (Option ↥S) where
  Adj
    | .some x,.some y => G.Adj x.val y.val
    | .some x,none | none,.some x => portVertex G S x
    | none,none => False
  symm := ⟨by rintro (x|x) (y|y) adj <;> first | exact adj | exact adj.symm⟩
  loopless := ⟨fun w => by cases w with | none => exact id | some x => exact G.loopless.irrefl x.val⟩

def project (a : V) : Option ↥S := if ha : a∈S then some ⟨a,ha⟩ else none

omit [Fintype V] [DecidableRel G.Adj] in
theorem project_adj {a b : V} (ab : G.Adj a b) :
    project S a=project S b ∨ (capped G S).Adj (project S a) (project S b) := by
  by_cases ha : a∈S <;> by_cases hb : b∈S <;> simp only [project,ha,hb,↓reduceDIte] <;>
    first | exact Or.inr ab | exact Or.inr ⟨b,hb,ab⟩ | exact Or.inr ⟨a,ha,ab.symm⟩ | exact Or.inl trivial

theorem capped_rigid (rigid : VertexConnectivity G 3)
    (inside : 2≤S.card) (outside : 2≤Sᶜ.card) (few : (crossEdges G S Sᶜ).card≤3) :
    VertexConnectivity (capped G S) 3 := by
  have shore := shore_two_connected G rigid S inside outside few
  refine ⟨by rw [Fintype.card_option]; have := shore.1; change 2<Fintype.card ↥S at this; omega,?_⟩
  intro r hr c eq x hx y hy
  by_cases deleted : none∈r
  · have small := card_eraseNone_of_mem deleted
    cases x with
    | none => exact (hx deleted).elim
    | some x =>
      cases y with
      | none => exact (hy deleted).elim
      | some y =>
        exact shore.2 r.eraseNone (by omega) (fun z => c (some z))
          (fun a ha b hb edge => eq (some a) (ha ∘ mem_eraseNone.mpr) (some b)
            (hb ∘ mem_eraseNone.mpr) edge) x (hx ∘ mem_eraseNone.mp) y (hy ∘ mem_eraseNone.mp)
  · let ban := r.eraseNone.map (Function.Embedding.subtype (fun a => a∈S))
    have size : ban.card < 3 := by simpa [ban,card_eraseNone_of_not_mem deleted] using hr
    have good (a : V) : a∉ban ↔ project S a∉r := by
      by_cases ha : a∈S
      · let z : ↥S := ⟨a,ha⟩
        change z.val ∉ ban ↔ project S z.val ∉ r
        simp [ban,project,ha,z]
      · have no : a∉ban := fun h => by obtain ⟨z,_,rfl⟩ := mem_map.mp h; exact ha z.property
        simp [project,ha,no,deleted]
    have colour (a) (ha : a∉ban) (b) (hb : b∉ban) (adj : G.Adj a b) :
        c (project S a)=c (project S b) := by
      rcases project_adj G S adj with e|e
      · rw [e]
      · exact eq _ ((good _).mp ha) _ ((good _).mp hb) e
    have surj : Function.Surjective (project S) := by
      rintro (_|z)
      · obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0<Sᶜ.card)
        exact ⟨w,by simp [project,mem_compl.mp hw]⟩
      · exact ⟨z.val,by simp [project,z.property]⟩
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    exact rigid.2 ban size (fun a => c (project S a)) colour a ((good _).mpr hx) b ((good _).mpr hy)

theorem capped_smaller (outside : 2≤Sᶜ.card) :
    Fintype.card (Option ↥S) < Fintype.card V := by
  have eq := card_add_card_compl S
  rw [Fintype.card_option,Fintype.card_coe]
  omega

/-- The three crossing edges meet distinct vertices on the chosen shore. -/
theorem ports_injective (rigid : VertexConnectivity G 3) (inside : 2≤S.card)
    (outside : 2≤Sᶜ.card) (three : (crossEdges G S Sᶜ).card=3) :
    Function.Injective (inShore G S) := by
  let B := (crossEdges G S Sᶜ).image Prod.fst
  have all : B ⊆ S := by
    rintro _ hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact ((cross_mem G).mp he).1
  have high : 3≤B.card := by
    by_contra! few
    have size := shore_large G rigid S inside outside three.le
    obtain ⟨x,hx,ok⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card<S.card)
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<Sᶜ.card)
    have old (a) (ha : a∉B) (b) (hb : b∉B) (ab : G.Adj a b) : decide (a∈S) = decide (b∈S) := by
      apply decide_eq_decide.mpr
      constructor
      · intro aS
        by_contra bS
        exact ha (mem_image.mpr ⟨(a,b),(cross_mem G).mpr ⟨aS,mem_compl.mpr bS,ab⟩,rfl⟩)
      · intro bS
        by_contra aS
        exact hb (mem_image.mpr ⟨(b,a),(cross_mem G).mpr ⟨bS,mem_compl.mpr aS,ab.symm⟩,rfl⟩)
    have same := rigid.2 B few _ old x ok y (fun h => mem_compl.mp hy (all h))
    simp [hx,mem_compl.mp hy] at same
  have exactCard : B.card=(crossEdges G S Sᶜ).card := by
    exact (card_image_le).antisymm (three ▸ high)
  have inj := card_image_iff.mp exactCard
  exact fun a b eq => Subtype.ext (inj a.property b.property (congrArg Subtype.val eq))

end
end DistinctCycleLengths.V2.ThreeCut
