module
public import DistinctCycleLengths.StructureSpineWedge

/-! A unary series node adds a single edge to the root of the output spine.
Its presence in a flow records exactly the terminal parity. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees RigidApex Mesh.EarCount NetworkBudget
open scoped Classical
variable {E V : Type*}
def stem (g : E→V×V) (u : V) : Option E → Option V × Option V
  | none => (none,some u)
  | some e => onEnds some (g e)

theorem stem_moment (g : E→V×V) (u : V) (s : Finset (Option E)) (c : Option V→ZMod 2) :
    moment (stem g u) s c = (if none∈s then c none+c (some u) else 0) + moment g s.eraseNone (c ∘ some) := by
  classical
  have eq : moment (stem g u) (s.erase none) c=moment g s.eraseNone (c ∘ some) := by
    rw [←map_some_eraseNone]
    simp only [moment,sum_map,Function.Embedding.some_apply,stem,onEnds,Function.comp_apply]
  by_cases take : none∈s
  · have sum := sum_erase_add (s:=s) (fun e => c ((stem g u e).1)+c ((stem g u e).2)) take
    change moment (stem g u) (s.erase none) c+(c none+c (some u))=moment (stem g u) s c at sum
    rw [eq] at sum
    simpa [take,add_comm] using sum.symm
  · simpa [take] using eq

theorem stem_flow (g : E→V×V) (u v : V) (s : Finset (Option E)) (p : ZMod 2) :
    Flow (stem g u) none (some v) s p ↔
    (p=(if none∈s then 1 else 0)) ∧ Flow g u v s.eraseNone p := by
  constructor
  · intro f
    have h := f (fun z => match z with | none => 1 | some _ => 0)
    rw [stem_moment] at h
    have id : p=(if none∈s then 1 else 0) := by
      simpa [moment,Function.comp_def] using h.symm
    refine ⟨id,?_⟩
    intro c
    let c0 : Option V→ZMod 2 := fun z => z.elim 0 c
    have z := f c0
    rw [stem_moment] at z
    by_cases hit : none∈s
    · simp [c0,hit,id,Function.comp_def] at z
      simp [hit,id]
      linear_combination z - ZModModule.add_self (c u)
    · simpa [c0,hit,id,Function.comp_def] using z
  · rintro ⟨id,f⟩ c
    rw [stem_moment,f]
    by_cases hit : none∈s
    · simp [hit,id]
      linear_combination ZModModule.add_self (c (some u))
    · simp [hit,id]

namespace StationSpine
variable {P : Type} (N : P→Network) (S : StationSpine (P:=P))

def stemEdges : OutE S.extend.A (S.extend.privateEdges N) ≃ Option (OutE S.A (S.privateEdges N)) where
  toFun | .inl none => none | .inl (some a) => some (.inl a) | .inr w => some (.inr w)
  invFun | none => .inl none | some (.inl a) => .inl (some a) | some (.inr w) => .inr w
  left_inv := by rintro ((_ | a)|w) <;> rfl
  right_inv := by rintro (_|(a|w)) <;> rfl

def stemVerts : OutV S.extend.V (S.extend.privateVertices N) ≃ Option (OutV S.V (S.privateVertices N)) where
  toFun | .inl none => some (.inl none) | .inl (some none) => none
        | .inl (some (some a)) => some (.inl (some a)) | .inr w => some (.inr w)
  invFun | none => .inl (some none) | some (.inl none) => .inl none
         | some (.inl (some a)) => .inl (some (some a)) | some (.inr w) => .inr w
  left_inv := by rintro ((_ | (_|a))|w) <;> rfl
  right_inv := by rintro (_|((_ | a)|w)) <;> rfl

def stemIso : EndpointIso (S.extend.graph N) (stem (S.graph N) (.inl (some S.root))) where
  edge := stemEdges N S
  vertex := stemVerts N S
  incidence e := by
    have port (i) (z : External (Fin (N (S.owner i)).insideCount)) :
        stemVerts N S (outPort S.extend.site i z) = some (outPort S.site i z) := by rcases z with (_|_)|w <;> rfl
    rcases e with (_|a)|⟨i,b⟩
    · rfl
    · rfl
    · exact Prod.ext (port i ((N (S.owner i)).graph b).1) (port i ((N (S.owner i)).graph b).2)

end StationSpine
end DistinctCycleLengths.Structure
