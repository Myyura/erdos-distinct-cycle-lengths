module

public import DistinctCycleLengths.MeshZeroQuotient
public import DistinctCycleLengths.MeshBlockRows

/-! One integer length sample, with zero-length forest contraction followed
by positive integer subdivision and extraction of all profitable blocks. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.EarCount
open Finset Subdivision TwoTrees BlockSplit
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) (x : Fin m → ℕ)

def roundedSlot (j : ℕ) := ((cycles G).filter (fun C => ∑ e ∈ C, x e = j)).card

variable (F Z : Finset (Fin m))
abbrev PosEdges (Z : Finset (Fin m)) := {e : Fin m // e ∉ Z}
def quotientCode :=
  labelled (Fintype.equivFin (PosEdges Z)) (Fintype.equivFin (ForestComponents G F)) (positiveQuotient G F Z)
def positiveWeight (i : Fin (Fintype.card (PosEdges Z))) :=
  x ((Fintype.equivFin (PosEdges Z)).symm i).val
def retained (s : Finset (Fin (Fintype.card (PosEdges Z)))) : Finset (Fin m) :=
  s.map ((Fintype.equivFin (PosEdges Z)).symm.toEmbedding.trans (Function.Embedding.subtype (· ∉ Z)))

theorem quotient_circuit {s} (h : s ∈ cycles (quotientCode G F Z)) :
    Circuit (shrink G F) (retained Z s) := by
  let qi := Fintype.equivFin (PosEdges Z)
  let qv := Fintype.equivFin (ForestComponents G F)
  let u := s.map qi.symm.toEmbedding
  have eq : u.map qi.toEmbedding = s := by ext i; simp [u]
  have raw : Cycle (positiveQuotient G F Z) u := by
    apply (labelled_cycle qi qv _ u).mp
    rw [eq]
    exact (mem_filter.mp h).2
  have lift := cycle_of_embedding (positiveQuotient G F Z) (shrink G F)
    (Function.Embedding.subtype (· ∉ Z)) (Function.Embedding.refl _) (fun _ => rfl) raw
  apply (abstract_circuit_iff ..).mpr
  simpa only [u,map_map,qi,retained] using lift

theorem quotient_disjoint (hf : F ⊆ Z) (s : Finset (Fin (Fintype.card (PosEdges Z)))) :
    Disjoint (retained Z s) F := by
  apply disjoint_left.mpr
  intro e he hz
  obtain ⟨i,-,rfl⟩ := mem_map.mp he
  exact ((Fintype.equivFin (PosEdges Z)).symm i).property (hf hz)

private theorem compare_quotient (hf : F ⊆ Z) (ind : Independent G F) (z : ∀ e ∈ F, x e = 0) :
    (cycles (quotientCode G F Z)).card ≤ (cycles G).card ∧
    ∀ j, ((cycles (quotientCode G F Z)).filter (fun S => ∑ i ∈ S, positiveWeight x Z i = j)).card ≤
      roundedSlot G x j := by
  let H := quotientCode G F Z
  let lift (s : Finset (Fin (Fintype.card (PosEdges Z)))) := forestLift G F (retained Z s)
  have spec {s} (hs : s ∈ cycles H) : QuotientEven G F (retained Z s) :=
    ⟨quotient_disjoint F Z hf _,(quotient_circuit G F Z hs).2.1⟩
  have cycle {s} (hs : s ∈ cycles H) : lift s ∈ cycles G :=
    forestLift_cycle ind (quotient_disjoint F Z hf _) (quotient_circuit G F Z hs)
  have length {s} (hs : s ∈ cycles H) : ∑ e ∈ lift s, x e = ∑ i ∈ s, positiveWeight x Z i := by
    rw [show lift s = _ from rfl,forestLift_length (spec hs) x z]
    simp [retained,positiveWeight]
  have inj {s t} (hs : s ∈ cycles H) (ht : t ∈ cycles H) (eq : lift s = lift t) : s=t :=
    map_injective _ (forestLift_inj (spec hs) (spec ht) eq)
  let f (s : ↥(cycles H)) : ↥(cycles G) := ⟨lift s.val,cycle s.property⟩
  have fInj : Function.Injective f := fun s t eq => Subtype.ext (inj s.property t.property (congrArg Subtype.val eq))
  refine ⟨by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f fInj,?_⟩
  intro j
  let g (s : ↥((cycles H).filter (fun S => ∑ i ∈ S, positiveWeight x Z i = j))) :
      ↥((cycles G).filter (fun C => ∑ e ∈ C, x e = j)) :=
    ⟨lift s.val,mem_filter.mpr ⟨cycle (mem_filter.mp s.property).1,
      (length (mem_filter.mp s.property).1).trans (mem_filter.mp s.property).2⟩⟩
  have gInj : Function.Injective g := fun s t eq => Subtype.ext
    (inj (mem_filter.mp s.property).1 (mem_filter.mp t.property).1 (congrArg Subtype.val eq))
  simpa only [roundedSlot,Fintype.card_coe] using Fintype.card_le_of_injective g gInj

/-- One sample's column multiplicities. Their edge and rank bills are
compared to the exact rounded cost and to the zero-slot count. -/
theorem sample_rows_supported_at (P : ∀ {m n : ℕ}, Edges m n → Prop)
    (allow : ∀ (F Z : Finset (Fin m)) (_ : Independent G F) (_ : F ⊆ Z)
      (d : Fin (Fintype.card (PosEdges Z)) → ℕ) (_ : ∀e∈F,x e=0) (_ : ∀i,d i+1=positiveWeight x Z i) {A U}
      (h : Inside (unitGraph (quotientCode G F Z) d) A U),
      P (encoded _ h)) {k : ℕ} (hk : 0 < k) (hn : 0 < n) (hq : (cycles G).card ≤ k^2) :
    ∃ z : MeshBlock k → ℕ, (∀ b, 0 < z b → P b.val.2.2) ∧ (∀ j, load z j ≤ roundedSlot G x (j.val+1)) ∧
      2*k*(m+1-n) + edgeBill z ≤ (∑ e, x e) + 2*k*(rankBill z + roundedSlot G x 0) := by
  let Z := univ.filter (fun e => x e=0)
  obtain ⟨F,hf,ind,lost,-⟩ := zero_forest G Z
  have zf (e) (he : e ∈ F) : x e=0 := (mem_filter.mp (hf he)).2
  have del : (Z \ F).card ≤ roundedSlot G x 0 := by
    apply lost.trans; apply card_le_card
    intro C hC
    obtain ⟨hc,sub⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨hc,sum_eq_zero (fun e he => (mem_filter.mp (sub he)).2)⟩
  let H := quotientCode G F Z
  let w := positiveWeight x Z
  have pos (i) : 0 < w i := Nat.pos_of_ne_zero (fun h =>
    ((Fintype.equivFin (PosEdges Z)).symm i).property (mem_filter.mpr ⟨mem_univ _,h⟩))
  let d := fun i => w i - 1
  have dw (i) : d i + 1 = w i := Nat.sub_add_cancel (pos i)
  have compare := compare_quotient G x F Z hf ind zf
  have hq' : (cycles (unitGraph H d)).card ≤ k^2 := (card_subdivision_cycles H d).le.trans (compare.1.trans hq)
  have nv : 0 < Fintype.card (Node (Fin (Fintype.card (ForestComponents G F))) d) := by
    let v : Fin n := ⟨0,hn⟩
    let c : ForestComponents G F := cl (fun e : ↥F => G e.val) v
    exact Fintype.card_pos_iff.mpr ⟨.inl ((Fintype.equivFin _) c)⟩
  obtain ⟨z,good,slots,bill⟩ := unit_rows_supported P (fun hi => allow F Z ind hf d zf dw hi) hk nv hq'
  refine ⟨z,good,fun j => ?_,?_⟩
  · apply (slots j).trans
    rw [cycleCount_subdivision]
    simpa only [dw] using compare.2 (j.val+1)
  · let a := Fintype.card (PosEdges Z)
    let b := Fintype.card (ForestComponents G F)
    have rank : m+1-n ≤ (a+1-b) + roundedSlot G x 0 :=
      (quotient_rank_budget G F Z ind hf).trans (Nat.add_le_add_left del _)
    have cost : ∑ i, w i = ∑ e, x e := by
      rw [show (∑ i, w i) = ∑ e : PosEdges Z, x e.val from (Fintype.equivFin (PosEdges Z)).symm.sum_comp (fun e => x e.val)]
      rw [← sum_filter_add_sum_filter_not univ (fun e => e ∈ Z) x]
      have zero : ∑ e ∈ univ.filter (· ∈ Z), x e = 0 := sum_eq_zero (fun e he => (mem_filter.mp (mem_filter.mp he).2).2)
      rw [zero,zero_add]
      exact sum_subtype (univ.filter (· ∉ Z)) (by simp) x |>.symm
    rw [full_edge_count,full_vertex_count] at bill
    have count : (∑ i, (d i+1)) = a + ∑ i, d i := by simp [a,sum_add_distrib,Nat.add_comm]
    have physical : (∑ i, (d i+1)) = ∑ e, x e := by simpa only [dw] using cost
    have same : (∑ i, (d i+1)) + 1 - (b + ∑ i, d i) = a+1-b := by omega
    change 2*k*((∑ i, (d i+1)) + 1 - (b + ∑ i, d i)) + edgeBill z ≤
      (∑ i, (d i+1)) + 2*k*rankBill z at bill
    rw [same,physical] at bill
    have bound := Nat.mul_le_mul_left (2*k) rank
    rw [Nat.mul_add] at bound ⊢
    omega


theorem sample_rows_supported (P : ∀ {m n : ℕ}, Edges m n → Prop)
    (allow : ∀ (F Z : Finset (Fin m)) (_ : Independent G F) (_ : F ⊆ Z)
      (d : Fin (Fintype.card (PosEdges Z)) → ℕ) {A U}
      (h : Inside (unitGraph (quotientCode G F Z) d) A U),
      P (encoded _ h)) {k : ℕ} (hk : 0 < k) (hn : 0 < n) (hq : (cycles G).card ≤ k^2) :
    ∃ z : MeshBlock k → ℕ, (∀ b, 0 < z b → P b.val.2.2) ∧ (∀ j, load z j ≤ roundedSlot G x (j.val+1)) ∧
      2*k*(m+1-n) + edgeBill z ≤ (∑ e, x e) + 2*k*(rankBill z + roundedSlot G x 0) :=
  sample_rows_supported_at G x P (fun F Z ind sub d _ _ {_ _} h => allow F Z ind sub d h) hk hn hq

theorem sample_rows {k : ℕ} (hk : 0 < k) (hn : 0 < n) (hq : (cycles G).card ≤ k^2) :
    ∃ z : MeshBlock k → ℕ, (∀ j, load z j ≤ roundedSlot G x (j.val+1)) ∧
      2*k*(m+1-n) + edgeBill z ≤ (∑ e, x e) + 2*k*(rankBill z + roundedSlot G x 0) := by
  obtain ⟨z,_,s,b⟩ := sample_rows_supported G x (fun _ => True) (fun _ _ _ _ _ {_ _} _ => trivial) hk hn hq
  exact ⟨z,s,b⟩

end
end DistinctCycleLengths.Mesh.EarCount
