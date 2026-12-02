module

public import DistinctCycleLengths.RigidPaths
public import DistinctCycleLengths.MeshGeodesic

/-! Every connected, edge-labelled two-terminal network contains a simple
terminal path, even in the presence of parallel edges and loops. -/

@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph
open DistinctCycleLengths.TwoTrees
open DistinctCycleLengths.Mesh.EarCount

variable {B X W : Type*}

def underlying (g : B → X × X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ b, SameEnds (x,y) (g b)
  symm := by
    constructor
    rintro x y ⟨hn,b,h|h⟩
    · exact ⟨hn.symm,b, Or.inr (congrArg Prod.swap h)⟩
    · exact ⟨hn.symm,b, Or.inl (congrArg Prod.swap h)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem underlying_connected (g : B → X × X) (h : Whole g) : (underlying g).Connected := by
  classical
  have : Nonempty X := ⟨h.1.choose⟩
  constructor
  intro x y
  let c (z : X) := decide ((underlying g).Reachable x z)
  have align (b : B) : c (g b).1 = c (g b).2 := by
    by_cases e : (g b).1 = (g b).2
    · rw [e]
    have a : (underlying g).Adj (g b).1 (g b).2 := ⟨e,b,Or.inl rfl⟩
    have iff : (underlying g).Reachable x (g b).1 ↔ (underlying g).Reachable x (g b).2 :=
      ⟨(·.trans a.reachable),(·.trans a.symm.reachable)⟩
    simp only [c,iff]
  simpa [c] using h.2 c (fun b _ _ _ => align b) x trivial y trivial

private theorem realize_path (g : B → External W × External W) (d : ℕ)
    (v : Fin ((d+1)+1) ↪ External W) (first : v 0 = .inl false)
    (last : v (Fin.last (d+1)) = .inl true)
    (adj : ∀ i : Fin (d+1), (underlying g).Adj (v i.castSucc) (v i.succ)) :
    Nonempty (ChosenPath g d) := by
  have private_vertex (j : Fin d) : ∃ w, v j.succ.castSucc = .inr w := by
    cases h : v j.succ.castSucc with
    | inr w => exact ⟨w,rfl⟩
    | inl b =>
      cases b
      · have bad := congrArg Fin.val (v.injective (h.trans first.symm))
        simp at bad
      · have bad := congrArg Fin.val (v.injective (h.trans last.symm))
        simp at bad
        omega
  choose inner hinner using private_vertex
  let f : Fin d ↪ W := ⟨inner,fun i j h => by
    have same := v.injective ((hinner i).trans ((congrArg Sum.inr h).trans (hinner j).symm))
    apply Fin.ext
    simpa using congrArg Fin.val same⟩
  choose edge he using fun i => (adj i).2
  have einj : Function.Injective edge := by
    intro i j h
    have eq (k) : s(v k.castSucc,v k.succ) = s((g (edge k)).1,(g (edge k)).2) := by
      rcases he k with f|f
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Prod.fst f,congrArg Prod.snd f⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Prod.fst f,congrArg Prod.snd f⟩)
    have same := (eq i).trans (h ▸ (eq j).symm)
    rcases Sym2.eq_iff.mp same with ⟨s,_⟩|⟨s,t⟩
    · exact Fin.ext (congrArg (fun z : Fin ((d+1)+1) => z.val) (v.injective s))
    · have hs := congrArg Fin.val (v.injective s)
      have ht := congrArg Fin.val (v.injective t)
      simp at hs ht
      omega
  refine ⟨⟨f,⟨edge,einj⟩,?_⟩⟩
  intro i
  have step : localStep f i = (v i.castSucc,v i.succ) := by
    apply Prod.ext
    · cases i using Fin.cases with
      | zero => exact first.symm
      | succ j => exact (hinner j).symm
    · cases i using Fin.lastCases with
      | last =>
        simpa only [localStep,Fin.lastCases_last, show (Fin.last d).succ = Fin.last (d+1) from Fin.ext rfl] using last.symm
      | cast j =>
        simpa only [localStep,Fin.lastCases_castSucc, show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl, show f j = inner j from rfl] using (hinner j).symm
  rw [step]
  exact he i

theorem exists_chosen_path (g : B → External W × External W) (h : Whole g) :
    ∃ d, Nonempty (ChosenPath g d) := by
  obtain ⟨⟨n,v,inj,first,last,edges⟩⟩ := exists_induced_path
    (underlying_connected g h (.inl false) (.inl true))
  cases n with
  | zero =>
    have eq : (0 : Fin 1) = Fin.last 0 := rfl
    rw [← eq,first] at last
    simp at last
  | succ d =>
    exact ⟨d,realize_path g d ⟨v,inj⟩ first last (fun i => (edges _ _).mpr (Or.inl rfl))⟩

end DistinctCycleLengths.RigidApex
