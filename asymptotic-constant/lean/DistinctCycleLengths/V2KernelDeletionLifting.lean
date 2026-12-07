module
public import DistinctCycleLengths.V2KernelDeletionEntropy

/-! Every input row in the dense deletion inequality can be supplied on
the actual graph obtained by removing the designated edge. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Deletion
open Finset Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n)
abbrev Survives (d : Fin m) := {e : Fin m // e≠d}
def erased (d : Fin m) (e : Survives d) := G e.val
abbrev Child (d : Fin m) := {S : Finset (Survives d) // Circuit (erased G d) S}
abbrev Avoid (d : Fin m) := {c : Actual G // d∉c.val}

theorem mapped_even (d : Fin m) (T : Finset (Survives d)) :
    Circulation G (T.map (Function.Embedding.subtype _)) ↔ Circulation (erased G d) T := by
  simp only [Circulation,moment,sum_map,erased,Function.Embedding.coe_subtype]

theorem mapped_cycle (d : Fin m) (S : Finset (Survives d)) :
    Circuit G (S.map (Function.Embedding.subtype _)) ↔ Circuit (erased G d) S := by
  constructor
  · rintro ⟨non,even,minimal⟩
    refine ⟨by simpa using non,(mapped_even G d S).mp even,?_⟩
    intro T sub ev
    simpa using minimal _ (map_subset_map.mpr sub) ((mapped_even G d T).mpr ev)
  · rintro ⟨non,even,minimal⟩
    refine ⟨non.map,(mapped_even G d S).mpr even,?_⟩
    intro T sub ev
    let U := T.subtype (· ≠ d)
    have eq : U.map (Function.Embedding.subtype _)=T := subtype_map_of_mem (fun _ ht => property_of_mem_map_subtype S (sub ht))
    have inc : U⊆S := map_subset_map.mp (eq ▸ sub)
    have lifted : Circulation G (U.map (Function.Embedding.subtype _)) := eq.symm ▸ ev
    rcases minimal _ inc ((mapped_even G d U).mp lifted) with emp|all
    · left; rw [←eq,emp,map_empty]
    · right;rw [←eq,all]

def map (d : Fin m) : Child G d ≃ Avoid G d where
  toFun c := ⟨⟨c.val.map (Function.Embedding.subtype _),(mem_cycles_iff ..).mpr
    ((abstract_circuit_iff ..).mp ((mapped_cycle G d _).mpr c.property))⟩,notMem_map_subtype_of_not_property _ (not_not.mpr rfl)⟩
  invFun c := ⟨c.val.val.subtype (· ≠ d),(mapped_cycle G d _).mp (by
    rw [subtype_map_of_mem (p:=fun x => x≠d) (s:=c.val.val) (fun e he eq => c.property (eq ▸ he))]
    exact (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp c.val.property))⟩
  left_inv c := by apply Subtype.ext;ext e;simp [e.property]
  right_inv c := by
    apply Subtype.ext;apply Subtype.ext
    exact subtype_map_of_mem (fun e he eq => c.property (eq ▸ he))

def extend (d : Fin m) (v : Child G d → ℝ) (c : Actual G) :=
  if h : d∉c.val then v ((map G d).symm ⟨c,h⟩) else 0

theorem total (d : Fin m) (v : Child G d → ℝ) (f : Actual G → ℝ → ℝ)
    (zero : ∀ c,f c 0=0) :
    ∑ c,f c (extend G d v c) = ∑ t : Child G d,f ((map G d t).val) (v t) := by
  let F (c : Actual G) := f c (extend G d v c)
  have split := Fintype.sum_subtype_add_sum_subtype (fun c : Actual G => d∉c.val) F
  change ∑ c,F c = _
  rw [←split,sum_eq_zero (s:=univ) (f:=fun c : {j : Actual G // ¬d∉j.val} => F c.val)
    (fun c _ => by simp [F,extend,Classical.not_not.mp c.property,zero]),add_zero]
  rw [← (map G d).sum_comp (fun c : Avoid G d => F c.val)]
  apply sum_congr rfl
  intro t _
  change f _ (extend G d v _) = _
  simp [extend,(map G d t).property]

theorem dense_payment (enough : 2≤m) (nv : 1≤n)
    (sources : ∀ d, Child G d → ℝ) (positive : ∀ d t,0≤sources d t)
    (unit : ∀ d (e : Survives d),(∑ t,if e∈t.val then sources d t else 0)=1)
    (budget : ∀ d,2*((m:ℝ)-n)≤alpha*∑ t,entropyValue (sources d t))
    (girth : ∀ c : Actual G,3≤c.val.card) (dense : 3*((n:ℝ)-1)≤m) :
    Coverage G stateMass kernelPaying := by
  let u (d) := extend G d (sources d)
  have pos (d c) : 0≤u d c := by
    unfold u extend
    split <;> first | exact positive .. | rfl
  have zero (d c) (inside : d∈c.val) : u d c=0 := by simp [u,extend,inside]
  have load (d e : Fin m) (ne : d≠e) : (∑ c,if e∈c.val then u d c else 0)=1 := by
    let f (c : Actual G) (w : ℝ) := if e∈c.val then w else 0
    have trans := total G d (sources d) f (fun c => by simp [f])
    change (∑ c,f c (extend G d (sources d) c))=1
    rw [trans,←unit d ⟨e,ne.symm⟩]
    apply sum_congr rfl
    intro t _
    have eq : e∈((map G d t).val).val ↔ (⟨e,ne.symm⟩ : Survives d) ∈ t.val := by
      change e∈t.val.map (Function.Embedding.subtype _) ↔ _
      exact mem_map' (f:=Function.Embedding.subtype _) (a:=⟨e,ne.symm⟩)
    simp [f,eq]
  have sums (d) : (∑ c,entropyValue (u d c))=∑ t,entropyValue (sources d t) :=
    total G d (sources d) (fun _ w => entropyValue w) (by simp [entropyValue])
  apply kernel_payment_of_weights G (deletionMean G u)
    (fun c => div_nonneg (sum_nonneg fun d _ => pos d c) (by exact_mod_cast (by omega : 0≤(m:ℤ)-1)))
    (deletion_load G u enough zero load)
  exact dense_deletion G u enough nv pos zero load (fun d => (sums d).symm ▸ budget d) girth dense

end
end DistinctCycleLengths.V2.TwoState.Hull.Deletion
