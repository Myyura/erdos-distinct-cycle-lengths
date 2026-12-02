module

public import DistinctCycleLengths.CutoffOutputResources

/-! A length-preserving injection for the retained cycles in every sample,
before averaging the laws of the pieces. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily BlockSplit Subdivision
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n)

abbrev RetainedCycle (P : Finset (Piece G)) := (p : ↥P) × ↥(cycles (encoded G p.val.property.2.1))

def cycleSource {P : Finset (Piece G)} (x : RetainedCycle G P) : ↥(cycles G) :=
  ⟨x.2.val.map (edgeEmbedding (edges G x.1.val)),encoded_cycle G x.1.val.property.2.1 x.2.property⟩

theorem sample_cycle_injection {P : Finset (Piece G)} (sep : Separate G P) :
    Function.Injective (cycleSource (P:=P) G) ∧ ∀ (x : RetainedCycle G P) (w : Fin m → ℝ),
      lengthOn x.2.val (lengths G x.1.val w) = lengthOn (cycleSource G x).val w := by
  refine ⟨?_,fun x w => restricted_length G x.1.val x.2.val w⟩
  rintro ⟨a,A⟩ ⟨b,B⟩ eq
  have same := congrArg Subtype.val eq
  change A.val.map (edgeEmbedding (edges G a.val)) = B.val.map (edgeEmbedding (edges G b.val)) at same
  have ab : a=b := by
    by_contra diff
    have dis := sep a.val a.property b.val b.property (fun v => diff (Subtype.ext v))
    obtain ⟨e,he⟩ := ((mem_cycles_iff G _).mp (cycleSource G (P:=P) ⟨a,A⟩).property).1.1
    have left : e ∈ A.val.map (edgeEmbedding (edges G a.val)) := he
    have right := same ▸ left
    obtain ⟨i,_,eqa⟩ := mem_map.mp left
    obtain ⟨j,_,eqb⟩ := mem_map.mp right
    have ha : e ∈ edges G a.val := eqa ▸ ((edges G a.val).equivFin.symm i).property
    have hb : e ∈ edges G b.val := eqb ▸ ((edges G b.val).equivFin.symm j).property
    exact disjoint_left.mp dis ha hb
  subst b
  have raw := map_injective _ same
  exact congrArg (Sigma.mk a) (Subtype.ext raw)

end
end DistinctCycleLengths.Mesh.Cutoff
