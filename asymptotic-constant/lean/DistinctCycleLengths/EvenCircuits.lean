module

public import DistinctCycleLengths.MeshForest
public import DistinctCycleLengths.MeshRelabel

/-! Minimal nonempty binary circulations are precisely undirected cycles. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision
open scoped BigOperators Classical
variable {m n : ℕ}

theorem cycle_minimal {G : Edges m n} {S : Finset (Fin m)} (h : Cycle G S) :
    MinimalEven G S := by
  classical
  have evenS : EvenEdges G S := by
    intro v
    rcases h.2 v with h₀|h₂
    · simp [boundary,h₀]
    · rw [boundary,h₂]; decide
  refine ⟨h.1.1, evenS, ?_⟩
  intro B sub evenB
  by_cases emp : B = ∅
  · exact Or.inl emp
  right
  obtain ⟨f,hf⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  let U := support G B
  have touch {v} (hv : v ∈ U) {e} (he : e ∈ S)
      (inc : (G e).1 = v ∨ (G e).2 = v) : e ∈ B := by
    by_contra hn
    have dp : 0 < degree G B v := (support_degree G B v).mp hv
    obtain ⟨u,hu⟩ := ZMod.natCast_eq_zero_iff_even.mp (evenB v)
    have de : 0 < (if (G e).1 = v then 1 else 0) + (if (G e).2 = v then 1 else 0) := by
      rcases inc with h|h <;> simp [h]
    have dsub : degree G (insert e B) v ≤ degree G S v :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset he sub)
    simp only [degree,sum_insert hn] at dsub
    change _ + degree G B v ≤ degree G S v at dsub
    rcases h.2 v with h|h <;> omega
  have align (e) (he : e ∈ S) :
      decide ((G e).1 ∈ U) = decide ((G e).2 ∈ U) := by
    apply decide_eq_decide.mpr
    exact ⟨fun hu => mem_union_right _ (mem_image_of_mem _ (touch hu he (Or.inl rfl))),
      fun hu => mem_union_left _ (mem_image_of_mem _ (touch hu he (Or.inr rfl)))⟩
  apply subset_antisymm sub
  intro e he
  have col := h.1.2 (fun v => decide (v ∈ U)) align e he f (sub hf)
  have hf' : (G f).1 ∈ U := mem_union_left _ (mem_image_of_mem _ hf)
  have hu : (G e).1 ∈ U := by simpa [hf'] using col
  exact touch hu he (Or.inl rfl)

variable {E V : Type*}

def moment (G : E → V × V) (S : Finset E) (c : V → ZMod 2) :=
  ∑ e ∈ S, (c (G e).1 + c (G e).2)

def Circulation (G : E → V × V) (S : Finset E) : Prop := ∀ c, moment G S c = 0

def Circuit (G : E → V × V) (S : Finset E) : Prop :=
  S.Nonempty ∧ Circulation G S ∧ ∀ T ⊆ S, Circulation G T → T = ∅ ∨ T = S

theorem moment_boundary (G : Edges m n) (S : Finset (Fin m)) (c : Fin n → ZMod 2) :
    moment G S c = ∑ v, boundary G S v * c v := by
  simp only [boundary,degree,Nat.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  unfold moment
  apply sum_congr rfl
  intro e _
  simp [add_mul, sum_add_distrib]

theorem circulation_iff {G : Edges m n} {S : Finset (Fin m)} :
    Circulation G S ↔ EvenEdges G S := by
  constructor
  · intro h v
    have q := h (fun u => if u = v then 1 else 0)
    simpa [moment_boundary] using q
  · intro h c
    rw [moment_boundary]
    exact sum_eq_zero (fun v _ => by rw [h v,zero_mul])

theorem circuit_iff {G : Edges m n} {S : Finset (Fin m)} : Circuit G S ↔ Cycle G S := by
  have eq : Circuit G S ↔ MinimalEven G S := by simp [Circuit,MinimalEven,circulation_iff]
  exact eq.trans ⟨minimal_cycle,cycle_minimal⟩

theorem labelled_circulation (i : E ≃ Fin m) (j : V ≃ Fin n) (G : E → V × V) (S : Finset E) :
    Circulation (labelled i j G) (S.map i.toEmbedding) ↔ Circulation G S := by
  constructor
  · intro h c
    simpa [moment] using h (c ∘ j.symm)
  · intro h c
    simpa [moment] using h (c ∘ j)

theorem labelled_circuit (i : E ≃ Fin m) (j : V ≃ Fin n) (G : E → V × V) (S : Finset E) :
    Circuit (labelled i j G) (S.map i.toEmbedding) ↔ Circuit G S := by
  classical
  constructor
  · rintro ⟨hne,h,minimal⟩
    refine ⟨by simpa using hne, (labelled_circulation ..).mp h, ?_⟩
    intro T sub even
    have sub' : T.map i.toEmbedding ⊆ S.map i.toEmbedding := Finset.map_subset_map.mpr sub
    simpa using minimal _ sub' ((labelled_circulation ..).mpr even)
  · rintro ⟨hne,h,minimal⟩
    refine ⟨by simpa using hne, (labelled_circulation ..).mpr h, ?_⟩
    intro T sub even
    have eq : (T.map i.symm.toEmbedding).map i.toEmbedding = T := by ext e; simp
    have sub' : T.map i.symm.toEmbedding ⊆ S := Finset.map_subset_map.mp (eq ▸ sub)
    have even' := (labelled_circulation i j G _).mp (eq ▸ even)
    rcases minimal _ sub' even' with ht|ht
    · left; rw [← eq,ht]; simp
    · right; rw [← eq,ht]

theorem abstract_circuit_iff [Fintype E] [Fintype V] [DecidableEq V] (G : E → V × V) (S : Finset E) :
    Circuit G S ↔ Cycle G S := by
  classical
  let i := Fintype.equivFin E
  let j := Fintype.equivFin V
  rw [← labelled_circuit i j G S, circuit_iff, ← cycleSet_iff, labelled_cycle]
end DistinctCycleLengths.Mesh.EarCount
