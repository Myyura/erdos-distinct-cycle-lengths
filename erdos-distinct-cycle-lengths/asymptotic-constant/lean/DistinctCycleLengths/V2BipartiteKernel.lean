module
public import DistinctCycleLengths.V2KernelClique

/-! Equal weights on all physical rectangles of a complete bipartite graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Bipartite
open Finset Real RigidApex Mesh Mesh.EarCount Mesh.Subdivision
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Physical edges are pairs with one vertex on each shore. -/
def graph (A B : Type) (e : A × B) : (A ⊕ B) × (A ⊕ B) := (.inl e.1, .inr e.2)

private def pairs (A : Type) [Fintype A] := (univ : Finset A).powersetCard 2

private theorem pair_card {A : Type} [Fintype A] (p : ↥(pairs A)) : p.val.card = 2 :=
  (mem_powersetCard.mp p.property).2

private def embedPair {A : Type} [Fintype A] (p : ↥(pairs A)) : Fin 2 ↪ A :=
  ((Fintype.equivFinOfCardEq (by exact (Fintype.card_coe p.val).trans (pair_card p))).symm.toEmbedding).trans
    (Function.Embedding.subtype (· ∈ p.val))

private theorem map_pair {A : Type} [Fintype A] (p : ↥(pairs A)) :
    (univ : Finset (Fin 2)).map (embedPair p) = p.val := by
  classical
  ext a
  simp [embedPair, ← Finset.map_map]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem rectangle (p : ↥(pairs A)) (q : ↥(pairs B)) :
    Circuit (graph A B) (p.val ×ˢ q.val) := by
  have unit : Mesh.Subdivision.Cycle (graph (Fin 2) (Fin 2)) univ := by
    constructor
    · refine ⟨univ_nonempty, ?_⟩
      intro c same e _ f _
      exact (same (e.1,0) (mem_univ _)).trans (same (f.1,0) (mem_univ _)).symm
    · intro v
      rcases v with i | i <;> fin_cases i <;>
        norm_num [degree, graph, Fintype.sum_prod_type, Fin.sum_univ_two] <;> decide +kernel
  have lifted := cycle_embedding (graph (Fin 2) (Fin 2)) (graph A B)
    ((embedPair p).prodMap (embedPair q)) ((embedPair p).sumMap (embedPair q))
    (fun _ => Or.inl rfl) unit
  apply (abstract_circuit_iff ..).mpr
  simpa only [← univ_product_univ,prodMap_map_product,map_pair] using lifted

private theorem nonempty_pair {T : Type} [Fintype T] (p : ↥(pairs T)) :
    p.val.Nonempty := card_pos.mp (by rw [pair_card]; decide)

omit [DecidableEq A] [DecidableEq B] in
private theorem rect_left (p u : ↥(pairs A)) (q v : ↥(pairs B))
    (eq : p.val ×ˢ q.val = u.val ×ˢ v.val) : p.val ⊆ u.val := by
  obtain ⟨y,hy⟩ := nonempty_pair q
  intro x hx
  exact (mem_product.mp (eq ▸ mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ u.val ×ˢ v.val)).1

omit [DecidableEq A] [DecidableEq B] in
private theorem rect_unique : Function.Injective
    (fun i : ↥(pairs A) × ↥(pairs B) => i.1.val ×ˢ i.2.val) := by
  rintro ⟨p,q⟩ ⟨u,v⟩ eq
  have left := Finset.Subset.antisymm (rect_left p u q v eq) (rect_left u p v q eq.symm)
  have swap := congrArg (fun s : Finset (A × B) => s.map ⟨Prod.swap,Prod.swap_injective⟩) eq
  dsimp at swap
  simp only [map_swap_product] at swap
  exact Prod.ext (Subtype.ext left) (Subtype.ext (Finset.Subset.antisymm
    (rect_left _ _ _ _ swap) (rect_left _ _ _ _ swap.symm)))

private theorem pairs_through {T : Type} [Fintype T] [DecidableEq T] (t : T) :
    (univ.filter fun p : ↥(pairs T) => t ∈ p.val).card = Fintype.card T - 1 := by
  have count := card_filter_powersetCard_subset ({t} : Finset T) univ 2 (subset_univ _) (by simp)
  simp only [card_singleton,card_univ,Nat.reduceSub,Nat.choose_one_right,singleton_subset_iff] at count
  apply Eq.trans _ count
  apply card_bij (fun i _ => i.val)
  · intro i hi; exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
  · intro i _ j _ eq; exact Subtype.ext eq
  · intro s hs
    obtain ⟨hp,hit⟩ := mem_filter.mp hs
    exact ⟨⟨s,hp⟩,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩

private theorem incidence (e : A × B) :
    (univ.filter fun i : ↥(pairs A) × ↥(pairs B) => e ∈ i.1.val ×ˢ i.2.val).card
      = (Fintype.card A - 1) * (Fintype.card B - 1) := by
  simp only [mem_product]
  rw [←univ_product_univ, filter_product (fun i : ↥(pairs A) => e.1 ∈ i.val)
    (fun i : ↥(pairs B) => e.2 ∈ i.val), card_product, pairs_through, pairs_through]

private theorem height_four {w : ℝ} (pw : 0<w) (small : w≤1/512) : 8*w≤kernelHeight w := by
  have log2 := log_pos (by norm_num : 1<(2:ℝ))
  have lw := log_le_log pw small
  have binary : log (1/(512:ℝ)) = -9*log 2 := by
    rw [show (512:ℝ) = 2^9 by norm_num,one_div,log_inv,log_pow]; norm_num
  rw [binary] at lw
  have quot : log w/log 2 ≤ -9 := (div_le_iff₀ log2).mpr lw
  have factor : 8 ≤ alpha*((8/3-kappa)-kappa*(log w/log 2)) := by
    norm_num [alpha,beta,kappa] at ⊢
    linarith only [quot]
  convert mul_le_mul_of_nonneg_right factor pw.le using 1
  unfold kernelHeight
  ring

/-- An incidence design of genuine four-cycles gives a two-state payment. -/
theorem quadrangle_payment {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
    (g : E → V × V) (T : I → Finset E) (cycle : ∀ i, Circuit g (T i))
    (unique : Function.Injective T) (size : ∀ i, (T i).card=4) (nv : 1≤Fintype.card V)
    (d : ℕ) (large : 512≤d) (regular : ∀ e : E,(univ.filter (fun i => e∈T i)).card=d) :
    Coverage g stateMass kernelPaying := by
  let w : ℝ := 1/(d:ℝ)
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega)
  have wp : 0<w := by dsimp [w]; positivity
  have tiny : w≤1/512 := by apply one_div_le_one_div_of_le (by norm_num);exact_mod_cast large
  let D : Payment g := ⟨I,inferInstance,T,cycle,unique,fun _ _ => ⟨w,kernelHeight w⟩⟩
  have load : D.UnitLoads := by
    intro s e
    unfold Payment.load
    have weight : (∑ i,if e∈T i then w else 0) = 1 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,regular]
      exact mul_one_div_cancel dp.ne'
    convert! weight using 1
    apply sum_congr rfl; intro i _; by_cases h:e∈T i <;> simp [D,h]
  refine ⟨D,load,?_,?_⟩
  · intro i
    apply Mixture.pure
    right
    rw [show statesOf (D.label i) = (fun _ => ⟨w,kernelHeight w⟩) from funext (fun s => by cases s <;> rfl)]
    exact kernel_generated wp
  · have inc (e : E) : (∑ i, if e∈T i then w else 0)=1 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,regular]
      exact mul_one_div_cancel dp.ne'
    have count := sum_congr (s₁:=univ) rfl (fun e _ => inc e)
    rw [sum_comm] at count
    simp only [←sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,size,card_univ] at count
    change 2*((Fintype.card E:ℝ)-Fintype.card V+1) ≤ ∑ s,stateMass s*(∑ _i : I,kernelHeight w)
    rw [←sum_mul,stateMass_sum,one_mul,sum_const,nsmul_eq_mul]
    have height := mul_le_mul_of_nonneg_left (height_four wp tiny) (Nat.cast_nonneg (Fintype.card I) : (0:ℝ)≤_)
    have vn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast nv
    push_cast at count
    rw [card_univ]
    nlinarith only [height,count,vn]

set_option maxHeartbeats 1000000 in
/-- Every rectangle carries weight the reciprocal of the number of rectangles
through a given edge. This applies for unbounded and unequal shore sizes. -/
theorem complete_bipartite_payment (large : 512 ≤ (Fintype.card A - 1) * (Fintype.card B - 1)) :
    Coverage (graph A B) stateMass kernelPaying := by
  have apos : 1 ≤ Fintype.card A := by
    by_contra! h
    rw [show Fintype.card A - 1 = 0 by omega,zero_mul] at large
    omega
  exact quadrangle_payment (graph A B) (fun i : ↥(pairs A) × ↥(pairs B) => i.1.val ×ˢ i.2.val)
    (fun i => rectangle i.1 i.2) rect_unique (fun i => by rw [card_product,pair_card,pair_card])
    (by rw [Fintype.card_sum]; omega) _ large (fun e => by simpa using incidence (A := A) (B := B) e)

end
end DistinctCycleLengths.V2.TwoState.Hull.Bipartite
