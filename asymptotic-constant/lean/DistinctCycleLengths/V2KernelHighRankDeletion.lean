module
public import DistinctCycleLengths.V2C8SparseReduction
public import DistinctCycleLengths.V2KernelGibbs

/-! Once a deletion has rank at least 848, its baseline reserve
already meets the strong threshold. No description of the marks,
rigid torsos or exceptional catalogue entries is needed for these children. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex Mesh Mesh.EarCount Deletion
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem strongCredit_nonpositive_of_large {E V : Type} [Fintype E] [Fintype V]
    (g : E → V × V) (large : 846≤excessRank g) : strongCredit g≤0 := by
  have h : (846:ℝ)≤(excessRank g:ℝ) := by exact_mod_cast large
  simp only [excessRank,Int.cast_sub,Int.cast_natCast,Int.cast_one] at h
  unfold strongCredit scoreBaseline
  linarith only [h]

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

theorem all_high_rank_deletions (rigid : VertexConnectivity G 3) (large : 849≤sizeRank G)
    (leaves : KernelLeaves (sizeRank G-1)) (e : G.edgeSet) :
    HasOddReserve (ends (eraseEdge G e)) (strongCredit (ends (eraseEdge G e))) := by
  have hr := rank_eq_cast G rigid
  simp only [RigidApex.rank,edgeFinset_card] at hr
  have drop := erase_card G e
  have rank : excessRank (ends (eraseEdge G e))+2=((sizeRank G-1:ℕ):ℤ) := by unfold excessRank;omega
  have s := (simple_deletion_block_stage G rigid e).2 _ rank.le leaves
  exact s.elim id (fun p => odd_reserve_mono (strongCredit_nonpositive_of_large _ (by omega)) p.2)

variable {m n : ℕ} (H : Edges m n)

/-- Extend a nonnegative odd source from each physical edge deletion,
zero on every parent cycle through that edge. -/
theorem unit_means (hm : 2≤m) (v : ∀ d, Child H d → ℝ) (nonneg : ∀ d t,0≤v d t)
    (unit : ∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1)
    :
    let u := fun d => extend H d (v d)
    (∀ d c,0≤u d c) ∧ (∀ d c,d∈c.val → u d c=0) ∧ (∀ c,0≤deletionMean H u c) ∧
    (∀ e,(∑ c,if e∈c.val then deletionMean H u c else 0)=1) := by
  let u d := extend H d (v d)
  have p (d c) : 0≤u d c := by unfold u extend;split <;> first | exact nonneg .. | rfl
  have zero (d c) (hit : d∈c.val) : u d c=0 := by simp [u,extend,hit]
  have load (d e : Fin m) (ne : d≠e) : (∑ c,if e∈c.val then u d c else 0)=1 := by
    have trans := total H d (v d) (fun c x => if e∈c.val then x else 0) (by simp)
    change (∑ c,if e∈c.val then extend H d (v d) c else 0)=1
    rw [trans,←unit d ⟨e,ne.symm⟩]
    apply sum_congr rfl
    intro t _
    have eq : e∈((map H d t).val).val ↔ (⟨e,ne.symm⟩ : Survives d)∈t.val :=
      mem_map' (f:=Function.Embedding.subtype _) (a:=⟨e,ne.symm⟩)
    simp [eq]
  exact ⟨p,zero,fun c => div_nonneg (sum_nonneg fun d _ => p d c)
    (by exact_mod_cast (by omega : 0≤(m:ℤ)-1)),deletion_load H u hm zero load⟩

/-- The local geometric estimate in the mixed case uses only unit edge
loads and nonnegative child weights. Its reference is positive on the
surviving cycles. -/
def ReferenceBudget : Prop :=
  ∀ (v : ∀ d,Child H d → ℝ), (∀ d t,0≤v d t) →
    (∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1) →
    ∃ R : Fin m → Actual H → ℝ,(∀ d c,d∉c.val → 0<R d c) ∧
      (3398/1557:ℝ)*n-entropySlope*(33/25)≤entropySlope*referenceGain H (fun d => extend H d (v d)) R

/-- With constant reference one the charge is the incidence saving
`m - ∑ w`. Girth `k` bounds the total cycle weight by `m/k`. -/
theorem referenceBudget_of_girth_density (hm : 2≤m) (k : ℕ) (positive : 1≤k)
    (girth : ∀ c : Actual H,k≤c.val.card) (density : 9*k*n≤5*(k-1)*m) : ReferenceBudget H := by
  intro v pos unit
  let u d := extend H d (v d)
  let w := deletionMean H u
  obtain ⟨_,_,wp,load⟩ := unit_means H hm v pos unit
  have cnt : (∑ c,(c.val.card:ℝ)*w c)=m := count_loads H w load
  have mass : (k:ℝ)*(∑ c,w c)≤m := by
    rw [←cnt,mul_sum]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (by exact_mod_cast girth c) (wp c)
  have count : (9:ℝ)*k*n≤5*((k:ℝ)-1)*m := by
    exact_mod_cast (show 9*k*n≤5*(k-1)*m from density)
  have reserve : (9/5:ℝ)*n≤(m:ℝ)-∑ c,w c := by
    apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ (by exact_mod_cast (by omega : 0<k))
    nlinarith only [count,mass]
  have ratio : (3398/1557:ℝ)≤(9/5)*entropySlope := by
    unfold entropySlope
    have lp := Real.log_pos (by norm_num : 1<(2:ℝ))
    field_simp [lp.ne']
    unfold kappa
    linarith only [Real.log_two_lt_d9]
  have eq : referenceGain H u (fun _ _ => 1)=(m:ℝ)-∑ c,w c := by
    unfold referenceGain
    calc
      _ = ∑ c : Actual H,((c.val.card:ℝ)-1)*w c := by
        apply sum_congr rfl
        intro c _
        have card : ((c.valᶜ.card:ℕ):ℝ)+(c.val.card:ℝ)=m := by
          exact_mod_cast (show c.valᶜ.card+c.val.card=m by simp)
        simp only [Real.log_one,mul_zero,sum_const_zero,zero_add,sum_const,nsmul_eq_mul,mul_one]
        congr 1
        linarith only [card]
      _ = _ := by simp only [sub_mul,one_mul,sum_sub_distrib,cnt]
  refine ⟨fun _ _ => 1,fun _ _ _ => zero_lt_one,?_⟩
  change _≤entropySlope*referenceGain H u (fun _ _ => 1)
  rw [eq]
  have cost := mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (α:=ℝ) n)
  have gain := mul_le_mul_of_nonneg_left reserve entropySlope_pos.le
  nlinarith only [cost,gain,entropySlope_pos]

/-- The endpoint reference may also exploit actual odd character loads
on each child. -/
def CharacterReferenceBudget : Prop :=
  ∀ (v : ∀ d,Child H d → ℝ), (∀ d t,0≤v d t) →
    (∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1) →
    (∀ d (χ : Finset (Survives d) → ZMod 2), Character (erased H d) χ →
      NontrivialCharacter (erased H d) χ → 1≤∑ t : Child H d,if χ t.val≠0 then v d t else 0) →
    ∃ R : Fin m → Actual H → ℝ,(∀ d c,d∉c.val → 0<R d c) ∧
      (3398/1557:ℝ)*n-entropySlope*(33/25)≤entropySlope*referenceGain H (fun d => extend H d (v d)) R

theorem high_rank_character_reference_step (rigid : VertexConnectivity G 3) (large : 849≤sizeRank G)
    (leaves : KernelLeaves (sizeRank G-1)) (budget : CharacterReferenceBudget (numberedKernel (ends G)).graph) :
    HasReserve (ends G) (strongCredit (ends G)) := by
  let d := numberedKernel (ends G)
  obtain ⟨L⟩ := numbered_represents (ends G)
  have hr := rank_eq_cast G rigid
  simp only [RigidApex.rank,edgeFinset_card] at hr
  have hm : 2≤d.m := by change 2≤Fintype.card G.edgeSet;omega
  have child (e : Fin d.m) : HasOddReserve (erased d.graph e) (strongCredit (erased d.graph e)) := by
    obtain ⟨iso⟩ := erased_presentation G d L e
    rw [credit_relabelling iso]
    exact odd_reserve_transport iso.symm (all_high_rank_deletions G rigid large leaves _)
  choose v pos unit odd bd using fun e => all_circuit_odd (child e)
  obtain ⟨up,zero,wp,load⟩ := unit_means d.graph hm v pos unit
  have full := retained_characters d.graph hm v unit odd
  obtain ⟨R,href,bound⟩ := budget v pos unit odd
  have children (e : Fin d.m) : (3398/1557:ℝ)*((d.m:ℝ)-d.n)≤∑ c,entropyValue (extend d.graph e (v e) c) := by
    rw [show (∑ c,entropyValue (extend d.graph e (v e) c))=_ from
      total d.graph e (v e) (fun _ x => entropyValue x) (by simp [entropyValue])]
    have card : Fintype.card (Survives e)=d.m-1 := by simp [Survives,Fintype.card_subtype_compl]
    have b := bd e
    rw [card,Nat.cast_sub (by omega : 1≤d.m),Nat.cast_one,Fintype.card_fin] at b
    linarith only [b]
  have gain := mixed_reference_score d.graph (fun e => extend d.graph e (v e)) R hm up zero href children bound
  have dp : 0 < (d.m:ℝ)-1 := by exact_mod_cast (by omega : 0<(d.m:ℤ)-1)
  have score := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ)<0.56465) gain) dp.le
  have caps := numberedKernel_half_of_characters G rigid _ wp load full
  rw [←credit_relabelling L]
  apply reserve_transport L
  apply (numbered_reserve_iff d _).mpr
  refine ⟨_,fun c => ⟨wp c,caps c⟩,load,full,?_⟩
  simp only [d,strongCredit,Fintype.card_fin,add_sub_cancel]
  exact (sub_pos.mp score).le

theorem high_rank_reference_step (rigid : VertexConnectivity G 3) (large : 849≤sizeRank G)
    (leaves : KernelLeaves (sizeRank G-1)) (budget : ReferenceBudget (numberedKernel (ends G)).graph) :
    HasReserve (ends G) (strongCredit (ends G)) := by
  apply high_rank_character_reference_step G rigid large leaves
  exact fun v pos unit _ => budget v pos unit

/-- Even when triangles occur, `m≥2.7n` suffices at rank 849 and
above. For girth four the same test only needs `m≥2.4n`. -/
theorem high_rank_girth_step (rigid : VertexConnectivity G 3) (large : 849≤sizeRank G)
    (leaves : KernelLeaves (sizeRank G-1)) (k : ℕ) (hk : 1≤k)
    (girth : ∀ c : Actual (numberedKernel (ends G)).graph,k≤c.val.card)
    (dense : 9*k*Fintype.card W≤5*(k-1)*Fintype.card G.edgeSet) :
    HasReserve (ends G) (strongCredit (ends G)) := by
  apply high_rank_reference_step G rigid large leaves
  have hr := rank_eq_cast G rigid
  simp only [RigidApex.rank,edgeFinset_card] at hr
  exact referenceBudget_of_girth_density _ (by change 2≤Fintype.card G.edgeSet;omega) k hk girth dense

theorem high_rank_density_step (rigid : VertexConnectivity G 3) (large : 849≤sizeRank G)
    (leaves : KernelLeaves (sizeRank G-1)) (dense : 27*Fintype.card W≤10*Fintype.card G.edgeSet) :
    HasReserve (ends G) (strongCredit (ends G)) := by
  obtain ⟨L⟩ := numbered_represents (ends G)
  exact high_rank_girth_step G rigid large leaves 3 (by decide) (diagram_girth G _ L) (by simpa using dense)

def SparseLowDensitySources : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj],
    VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
    (∀ i,¬(explicitKernel i).represents (ends H)) →
    (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
    Fintype.card H.edgeSet < 3*(Fintype.card X-1) →
    (sizeRank H<849 ∨ 10*Fintype.card H.edgeSet<27*Fintype.card X) →
    HasReserve (ends H) (strongCredit (ends H))

theorem off_catalogue_entropy_of_low_density (finite : CatalogueBaseline)
    (base : SparseLowDensitySources) : OffCatalogueEntropy := by
  intro X _ _ H _ rigid cut off other
  have step : SparseInductionStep := by
    intro Y _ _ J _ jc jcCut miss miss' sparse leaves
    by_cases boundary : sizeRank J<849 ∨ 10*Fintype.card J.edgeSet<27*Fintype.card Y
    · exact base J jc jcCut miss miss' sparse boundary
    · push Not at boundary
      exact high_rank_density_step J jc boundary.1 leaves boundary.2
  obtain ⟨iso⟩ := numbered_represents (ends H)
  apply entropy_of_strong_reserve
  rw [credit_relabelling iso]
  exact reserve_transport iso.symm (strong_rank_reduction_step H finite step rigid cut off other)

end
end DistinctCycleLengths.V2.TwoState.Hull
