module
public import DistinctCycleLengths.V2KernelCharacterLoads
public import DistinctCycleLengths.MetricSpanningTrees

/-! Occurrence weights of partitions of actual even edge sets into simple
cycles. The character constraints follow from translation in the finite
binary cycle space and hold for any choice of partitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.EvenPartition
open Finset Mesh Mesh.EarCount Mesh.Subdivision RigidApex SimpleGraph
open scoped Classical symmDiff
noncomputable section
variable {m n : ℕ} {G : Edges m n}

/-- A decomposition into edge-disjoint physical cycles. -/
inductive Part (G : Edges m n) : Finset (Fin m) → Finset (Actual G) → Prop
  | nil : Part G ∅ ∅
  | cons {T P} (c : Actual G) (rest : Part G T P)
      (dis : Disjoint c.val T) (fresh : c ∉ P) : Part G (c.val ∪ T) (insert c P)

theorem Part.subset {S P} (p : Part G S P) : ∀ c ∈ P, c.val ⊆ S := by
  induction p with
  | nil => simp
  | cons c _ _ _ ih =>
    intro d hd
    rcases mem_insert.mp hd with eq | old
    · subst d; exact subset_union_left
    · exact (ih d old).trans subset_union_right

private theorem xor_even {S T} (a : Circulation G S) (b : Circulation G T) :
    Circulation G (S ∆ T) := by
  apply circulation_iff.mpr
  intro v
  rw [boundary_symmetric_difference, circulation_iff.mp a v, circulation_iff.mp b v, zero_add]

theorem exists_partition (S : Finset (Fin m)) (h : Circulation G S) :
    ∃ P, Part G S P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S=∅
    · subst S; exact ⟨_, .nil⟩
    obtain ⟨C, hc, sub⟩ := MetricTrees.even_contains_cycle G (circulation_iff.mp h)
      (nonempty_iff_ne_empty.mpr emp)
    let c : Actual G := ⟨C,hc⟩
    have cc := circuit_iff.mpr ((mem_cycles_iff ..).mp hc)
    have ev := xor_even h cc.2.1
    have diff : S ∆ C = S \ C := by ext e; simp [mem_symmDiff]; grind
    obtain ⟨P,rest⟩ := ih (S \ C) (sdiff_ssubset sub cc.1) (diff ▸ ev)
    have dis : Disjoint C (S \ C) := disjoint_left.mpr fun _ hc hs => (mem_sdiff.mp hs).2 hc
    have fresh : c ∉ P := by
      intro hin
      obtain ⟨e,he⟩ := cc.1
      exact (mem_sdiff.mp (rest.subset c hin he)).2 he
    have all : C ∪ (S \ C) = S := by ext e; simp; grind
    exact ⟨_, all ▸ (Part.cons c rest dis fresh)⟩

private theorem xor_disjoint {S T : Finset (Fin m)} (hd : Disjoint S T) : S ∆ T = S ∪ T := by
  ext e
  simp only [mem_symmDiff, mem_union]
  have no : e ∈ S → e ∉ T := fun es => disjoint_left.mp hd es
  tauto

private theorem part_even {S P} (p : Part G S P) : Circulation G S := by
  induction p with
  | nil => simp [Circulation,moment]
  | cons c _ dis _ ih =>
    have hc := (circuit_iff.mpr ((mem_cycles_iff ..).mp c.property)).2.1
    simpa [xor_disjoint dis] using xor_even hc ih

theorem Part.edge_count {S P} (p : Part G S P) (e : Fin m) :
    (∑ c ∈ P, if e ∈ c.val then (1:ℝ) else 0) = if e ∈ S then 1 else 0 := by
  induction p with
  | nil => simp
  | cons c _ dis fresh ih =>
    rw [sum_insert fresh, ih]
    by_cases he : e ∈ c.val
    · simp [he, (disjoint_left.mp dis he)]
    · simp [he]

theorem Part.detects {S P} (p : Part G S P) (χ : Finset (Fin m) → ZMod 2)
    (linear : Character G χ) (odd : χ S ≠ 0) : ∃ c ∈ P, χ c.val ≠ 0 := by
  induction p with
  | nil =>
    have z := linear ∅ ∅ (by simp [Circulation,moment]) (by simp [Circulation,moment])
    simp only [symmDiff_self] at z
    exact (odd (by simpa using (add_left_cancel (a:=χ ∅) (show χ ∅ + 0 = χ ∅ + χ ∅ by simpa using z)).symm)).elim
  | cons c rest dis fresh ih =>
    have hc := (circuit_iff.mpr ((mem_cycles_iff ..).mp c.property)).2.1
    have sum := linear _ _ hc (part_even rest)
    rw [xor_disjoint dis] at sum
    by_cases z : χ c.val = 0
    · obtain ⟨d,hd,dh⟩ := ih (by simpa [sum,z] using odd)
      exact ⟨d,mem_insert_of_mem hd,dh⟩
    · exact ⟨c,mem_insert_self ..,z⟩

abbrev Sample (G : Edges m n) := {S : Finset (Fin m) // Circulation G S}

private def translate (T : Sample G) : Sample G ≃ Sample G where
  toFun S := ⟨S.val ∆ T.val,xor_even S.property T.property⟩
  invFun S := ⟨S.val ∆ T.val,xor_even S.property T.property⟩
  left_inv S := Subtype.ext (by simp)
  right_inv S := Subtype.ext (by simp)

/-- Every nonzero binary character is balanced under the uniform law. -/
theorem double_odd_count (χ : Finset (Fin m) → ZMod 2)
    (linear : Character G χ) (nz : NontrivialCharacter G χ) :
    2 * (∑ S : Sample G, if χ S.val ≠ 0 then (1:ℝ) else 0) = Fintype.card (Sample G) := by
  obtain ⟨T,ev,hit⟩ := nz
  have one : χ T = 1 := by revert hit; generalize χ T = v; decide +revert
  let flag (S : Sample G) : ℝ := if χ S.val ≠ 0 then 1 else 0
  let flip := translate (G:=G) ⟨T,ev⟩
  have comp (S : Sample G) : flag S + flag (flip S) = 1 := by
    change (if χ S.val ≠ 0 then (1:ℝ) else 0) +
      (if χ (S.val ∆ T) ≠ 0 then 1 else 0) = 1
    rw [linear _ _ S.property ev, one]
    have bit : χ S.val = 0 ∨ χ S.val = 1 := by generalize χ S.val = v; decide +revert
    have two : (1:ZMod 2) + 1 = 0 := by decide
    rcases bit with b|b <;> simp [b,two]
  change 2*(∑ S,flag S)=_
  have total := sum_congr (s₁:=univ) rfl (fun S _ => comp S)
  simp only [sum_add_distrib,Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul,mul_one] at total
  linarith


/-- Twice the probability that the decomposition of a uniform even set
contains a particular cycle. -/
def weight (P : Sample G → Finset (Actual G)) (c : Actual G) : ℝ :=
  (∑ S, if c ∈ P S then (1:ℝ) else 0) * (2 / Fintype.card (Sample G))

private theorem weight_nonneg (P : Sample G → Finset (Actual G)) (c) :
    0 ≤ weight P c := by unfold weight; positivity

private theorem weighted_sum (P : Sample G → Finset (Actual G)) (f : Actual G → ℝ) :
    (∑ c, f c * weight P c) =
    (∑ S, ∑ c ∈ P S, f c) * (2 / Fintype.card (Sample G)) := by
  unfold weight
  simp_rw [←mul_assoc]
  rw [←sum_mul]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp [mul_ite]
  change ∑ i ∈ (univ : Finset (Actual G)) ∩ P S, f i = _
  rw [univ_inter]

private theorem card_positive : 0 < (Fintype.card (Sample G) : ℝ) := by
  have : Nonempty (Sample G) := ⟨⟨∅,by simp [Circulation,moment]⟩⟩
  exact_mod_cast Fintype.card_pos

theorem unit_load (P : Sample G → Finset (Actual G)) (ok : ∀ S, Part G S.val (P S))
    (e : Fin m) (used : ∃ S, Circulation G S ∧ e ∈ S) :
    (∑ c, if e ∈ c.val then weight P c else 0) = 1 := by
  have sum := weighted_sum P (fun c => if e ∈ c.val then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at sum
  rw [sum]
  simp_rw [fun S => (ok S).edge_count e]
  let χ := fun S : Finset (Fin m) => chi S e
  have linear : Character G χ := by
    intro S T _ _
    have two : (1:ZMod 2)+1=0 := by decide
    by_cases a : e ∈ S <;> by_cases b : e ∈ T <;> simp [χ,chi,mem_symmDiff,a,b,two]
  obtain ⟨T,ev,hit⟩ := used
  have fair := double_odd_count χ linear ⟨T,ev,by simp [χ,chi,hit]⟩
  simp only [χ,chi,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at fair
  rw [←mul_div_assoc, div_eq_iff (card_positive (G:=G)).ne',one_mul,mul_comm]
  simpa using fair

theorem character_load (P : Sample G → Finset (Actual G)) (ok : ∀ S, Part G S.val (P S))
    (χ : Finset (Fin m) → ZMod 2) (linear : Character G χ)
    (nz : NontrivialCharacter G χ) :
    1 ≤ ∑ c, if χ c.val ≠ 0 then weight P c else 0 := by
  have sum := weighted_sum P (fun c => if χ c.val ≠ 0 then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at sum
  rw [sum,←mul_div_assoc,le_div_iff₀ (card_positive (G:=G)),one_mul,mul_comm]
  rw [←double_odd_count χ linear nz]
  gcongr with S
  split
  · rename_i odd
    obtain ⟨c,inc,hit⟩ := (ok S).detects χ linear odd
    have le := single_le_sum (s:=P S) (f:=fun q : Actual G => if χ q.val ≠ 0 then (1:ℝ) else 0)
      (fun _ _ => by positivity) inc
    simpa [hit] using le
  · positivity


private theorem numbered_edge_used {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rigid : VertexConnectivity H 3)
    (e : Fin (numberedKernel (ends H)).m) :
    ∃ S, Circulation (numberedKernel (ends H)).graph S ∧ e ∈ S := by
  let d := numberedKernel (ends H)
  obtain ⟨L⟩ := numbered_represents (ends H)
  let v := (L.edge e).val.out.1
  obtain ⟨i,hi⟩ := realize_spoke H (L.edge e) (Sym2.out_fst_mem (L.edge e).val)
  have count := degree_marked_lower H rigid v i
  have deg := degree_lower H rigid v
  rw [← hi] at count
  have pos : 0 < (Deleted H v).edgeFinset.card+1-Fintype.card (Off v)+1 := by omega
  have lower := (Nat.le_mul_of_pos_right (H.degree v-1) pos).trans count
  obtain ⟨T,ht⟩ := Finset.card_pos.mp (show 0 < (markedCycles H (L.edge e)).card by omega)
  obtain ⟨hc,he⟩ := mem_filter.mp ht
  have circ := (abstract_circuit_iff (ends H) T).mpr (mem_filter.mp hc).2
  refine ⟨_,(L.symm.circuit T circ).2.1,?_⟩
  exact mem_map.mpr ⟨L.edge e,he,L.edge.symm_apply_apply e⟩

/-- On every three-vertex-connected finite simple graph *every* choice of
even-set decompositions has the full unit edge and character loads, and
hence satisfies the physical half cap. No score inequality is used here. -/
theorem rigid_weights {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rigid : VertexConnectivity H 3)
    (P : Sample (numberedKernel (ends H)).graph → Finset (Actual (numberedKernel (ends H)).graph))
    (ok : ∀ S, Part _ S.val (P S)) :
    (∀ c, 0 ≤ weight P c ∧ weight P c ≤ 1/2) ∧
    (∀ e, (∑ c, if e ∈ c.val then weight P c else 0) = 1) ∧
    fullCharacterLoad (numberedKernel (ends H)) (weight P) := by
  let d := numberedKernel (ends H)
  have unit := fun e => unit_load P ok e (numbered_edge_used H rigid e)
  have full : fullCharacterLoad d (weight P) := character_load P ok
  refine ⟨fun C => ⟨weight_nonneg P C, ?_⟩, unit, full⟩
  obtain ⟨B,ne,e,ec,eb⟩ := numberedKernel_meets_other H rigid C
  have cc := circuit_iff.mpr ((mem_cycles_iff ..).mp C.property)
  have bc := circuit_iff.mpr ((mem_cycles_iff ..).mp B.property)
  have miss : ¬ C.val ⊆ B.val := by
    intro sub
    rcases bc.2.2 _ sub cc.2.1 with emp|eq
    · exact cc.1.ne_empty emp
    · exact ne (Subtype.ext eq.symm)
  obtain ⟨f,fc,fb⟩ := Finset.not_subset.mp miss
  apply le_trans _ (joint_load_le_half d (weight P) unit full ⟨_,bc.2.1,eb,fb⟩)
  have le := single_le_sum (s:=univ) (f:=fun Q : Actual d.graph =>
    if e ∈ Q.val ∧ f ∈ Q.val then weight P Q else 0)
    (fun Q _ => by split <;> first | exact weight_nonneg P Q | exact le_rfl) (mem_univ C)
  simpa [ec,fc] using le

/-- The only additional check for such a Haar witness is its scalar
score, computed from its actual occurrence counts. -/
theorem entropy_of_partition_score {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rigid : VertexConnectivity H 3)
    (P : Sample (numberedKernel (ends H)).graph → Finset (Actual (numberedKernel (ends H)).graph))
    (ok : ∀ S, Part _ S.val (P S))
    (score : (3398/1557 : ℝ) * ((numberedKernel (ends H)).m -
      ((numberedKernel (ends H)).n : ℝ) + 1) ≤ ∑ c,entropyValue (weight P c)) :
    (numberedKernel (ends H)).hasEntropyWeights := by
  obtain ⟨caps,loads,_⟩ := rigid_weights H rigid P ok
  exact ⟨weight P,caps,loads,score⟩


/-- A doubled sample mass allows affine samples and convex mixtures of
different deterministic partitions. -/
def lawWeight {A : Type*} [Fintype A] (P : A → Finset (Actual G))
    (mass : A → ℝ) (c : Actual G) : ℝ :=
  ∑ a, if c ∈ P a then mass a else 0

private theorem law_sum {A : Type*} [Fintype A] (P : A → Finset (Actual G))
    (mass : A → ℝ) (f : Actual G → ℝ) :
    (∑ c, f c * lawWeight P mass c) =
    ∑ a, (∑ c ∈ P a, f c) * mass a := by
  unfold lawWeight
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  simp [mul_ite]
  change ∑ i ∈ (univ : Finset (Actual G)) ∩ P a, _ = _
  rw [univ_inter]

/-- Passing from sample parities to physical cycle weights works for any
finite law, even if the same even set has several different partitions. -/
theorem law_loads {A : Type*} [Fintype A] (samples : A → Sample G)
    (P : A → Finset (Actual G)) (ok : ∀ a, Part G (samples a).val (P a))
    (mass : A → ℝ) (nonneg : ∀ a, 0 ≤ mass a)
    (edge : ∀ e, (∑ a, if e ∈ (samples a).val then mass a else 0) = 1)
    (odd : ∀ χ, Character G χ → NontrivialCharacter G χ →
      1 ≤ ∑ a, if χ (samples a).val ≠ 0 then mass a else 0) :
    (∀ c, 0 ≤ lawWeight P mass c) ∧
    (∀ e, (∑ c, if e ∈ c.val then lawWeight P mass c else 0) = 1) ∧
    (∀ χ, Character G χ → NontrivialCharacter G χ →
      1 ≤ ∑ c, if χ c.val ≠ 0 then lawWeight P mass c else 0) := by
  refine ⟨fun c => sum_nonneg (fun a _ => by split <;> first | exact nonneg a | rfl), ?_, ?_⟩
  · intro e
    have sum := law_sum P mass (fun c => if e ∈ c.val then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at sum
    rw [sum]
    simp_rw [fun a => (ok a).edge_count e]
    simpa only [ite_mul,one_mul,zero_mul] using edge e
  · intro χ linear nz
    have sum := law_sum P mass (fun c => if χ c.val ≠ 0 then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at sum
    rw [sum]
    apply (odd χ linear nz).trans
    apply sum_le_sum
    intro a _
    split
    · rename_i hit
      obtain ⟨c, hc, hχ⟩ := (ok a).detects χ linear hit
      have le := single_le_sum (s:=P a) (f:=fun q => if χ q.val ≠ 0 then (1:ℝ) else 0)
        (fun _ _ => by positivity) hc
      simpa [hχ] using mul_le_mul_of_nonneg_right le (nonneg a)
    · exact mul_nonneg (sum_nonneg (fun _ _ => by positivity)) (nonneg a)

private def bit (x : ZMod 2) : ℝ := if x ≠ 0 then 1 else 0

private theorem bit_overlap (a b : ZMod 2) :
    2 * (if a ≠ 0 ∧ b ≠ 0 then (1:ℝ) else 0) = bit a + bit b - bit (a+b) := by
  have all : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
  have two : (1:ZMod 2)+1=0 := by decide
  rcases all a with rfl|rfl <;> rcases all b with rfl|rfl <;> simp [bit,two]
  norm_num

/-- Distinct nonzero characters on the cycle space have exactly one
quarter of their samples jointly odd. -/
theorem four_joint_count {χ η : Finset (Fin m) → ZMod 2} (lc : Character G χ)
    (le : Character G η) (nc : NontrivialCharacter G χ) (ne : NontrivialCharacter G η)
    (different : ∃ S, Circulation G S ∧ χ S ≠ η S) :
    4 * (∑ S : Sample G, if χ S.val ≠ 0 ∧ η S.val ≠ 0 then (1:ℝ) else 0) =
      Fintype.card (Sample G) := by
  let f := fun S => χ S + η S
  have lf : Character G f := by
    intro S T hS hT
    simp only [f,lc S T hS hT,le S T hS hT]
    abel
  obtain ⟨S,ev,diff⟩ := different
  have nf : NontrivialCharacter G f := by
    refine ⟨S,ev,?_⟩
    change χ S+η S ≠ 0
    revert diff
    generalize χ S = a, η S = b
    decide +revert
  have total := sum_congr (s₁:=univ) rfl (fun S : Sample G => fun _ => bit_overlap (χ S.val) (η S.val))
  simp only [←mul_sum,sum_sub_distrib,sum_add_distrib] at total
  have c := double_odd_count χ lc nc
  have e := double_odd_count η le ne
  have b := double_odd_count f lf nf
  change 2*(∑ S : Sample G,bit (χ S.val)) = _ at c
  change 2*(∑ S : Sample G,bit (η S.val)) = _ at e
  change 2*(∑ S : Sample G,bit (χ S.val+η S.val)) = _ at b
  linarith only [total,c,e,b]

/-- Twice the uniform probability on the affine hyperplane on which
`η` is odd. Its size is half the cycle space. -/
def affineMass (η : Finset (Fin m) → ZMod 2) (S : Sample G) : ℝ :=
  if η S.val ≠ 0 then 4 / Fintype.card (Sample G) else 0

private theorem affine_pair (η χ : Finset (Fin m) → ZMod 2) :
    (∑ S : Sample G, if χ S.val ≠ 0 then affineMass η S else 0) =
      (∑ S : Sample G, if χ S.val ≠ 0 ∧ η S.val ≠ 0 then (1:ℝ) else 0) *
      (4 / Fintype.card (Sample G)) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro S _
  by_cases a : χ S.val=0 <;> by_cases b : η S.val=0 <;> simp [affineMass,a,b]

theorem affine_unit {χ η : Finset (Fin m) → ZMod 2} (lc : Character G χ)
    (le : Character G η) (nc : NontrivialCharacter G χ) (ne : NontrivialCharacter G η)
    (different : ∃ S, Circulation G S ∧ χ S ≠ η S) :
    (∑ S : Sample G, if χ S.val ≠ 0 then affineMass η S else 0) = 1 := by
  rw [affine_pair,←mul_div_assoc,div_eq_iff (card_positive (G:=G)).ne',one_mul,mul_comm]
  exact four_joint_count lc le nc ne different

theorem affine_odd_load {χ η : Finset (Fin m) → ZMod 2} (lc : Character G χ)
    (le : Character G η) (nc : NontrivialCharacter G χ) (ne : NontrivialCharacter G η) :
    1 ≤ (∑ S : Sample G, if χ S.val ≠ 0 then affineMass η S else 0) := by
  by_cases diff : ∃ S, Circulation G S ∧ χ S ≠ η S
  · exact (affine_unit lc le nc ne diff).ge
  push Not at diff
  rw [affine_pair,←mul_div_assoc,le_div_iff₀ (card_positive (G:=G)),one_mul,mul_comm]
  simp_rw [fun S : Sample G => diff S.val S.property, and_self]
  have bal := double_odd_count η le ne
  linarith only [bal,card_positive (G:=G)]

/-- The full hypothesis about a conditioning character is only that it is
nonzero and differs, on actual even sets, from each edge coordinate.
The doubled affine occurrence masses then have the required edge and
character loads, for any partitions of the samples. -/
theorem affine_partition_loads (P : Sample G → Finset (Actual G))
    (ok : ∀ S, Part G S.val (P S))
    {η : Finset (Fin m) → ZMod 2} (linear : Character G η)
    (nz : NontrivialCharacter G η)
    (used : ∀ e, ∃ S, Circulation G S ∧ e ∈ S)
    (different : ∀ e, ∃ S, Circulation G S ∧ chi S e ≠ η S) :
    (∀ c, 0 ≤ lawWeight P (affineMass η) c) ∧
    (∀ e, (∑ c, if e ∈ c.val then lawWeight P (affineMass η) c else 0) = 1) ∧
    (∀ χ, Character G χ → NontrivialCharacter G χ →
      1 ≤ ∑ c, if χ c.val ≠ 0 then lawWeight P (affineMass η) c else 0) := by
  apply law_loads id P ok (affineMass η) (fun S => by unfold affineMass; split <;> positivity)
  · intro e
    let f := fun S : Finset (Fin m) => chi S e
    have lf : Character G f := by
      intro S T _ _
      have two : (1:ZMod 2)+1=0 := by decide
      by_cases a : e∈S <;> by_cases b : e∈T <;> simp [f,chi,mem_symmDiff,a,b,two]
    obtain ⟨S,ev,he⟩ := used e
    have nf : NontrivialCharacter G f := ⟨S,ev,by simp [f,chi,he]⟩
    have eq (T : Sample G) : f T.val ≠ 0 ↔ e ∈ T.val := by by_cases h : e∈T.val <;> simp [f,chi,h]
    simpa only [eq,id_eq] using affine_unit lf linear nf nz (different e)
  · exact fun χ lc nc => affine_odd_load lc linear nc nz

/-- The uniform even-set construction is available on every actual rigid
graph, with no choice of witnesses required of the caller. -/
theorem exists_rigid_weights {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rigid : VertexConnectivity H 3) :
    ∃ w : Actual (numberedKernel (ends H)).graph → ℝ,
      (∀ c, 0 ≤ w c ∧ w c ≤ 1/2) ∧
      (∀ e, (∑ c, if e ∈ c.val then w c else 0) = 1) ∧
      fullCharacterLoad (numberedKernel (ends H)) w := by
  let G := (numberedKernel (ends H)).graph
  choose P ok using fun S : Sample G => exists_partition S.val S.property
  exact ⟨_,rigid_weights H rigid P ok⟩


/-- Convex mixtures of actual cycle laws preserve both sets of constraints,
even if their sample partitions or conditioning characters differ. -/
theorem mixture_loads {I : Type*} [Fintype I] (p : I → ℝ)
    (positive : ∀ i, 0 ≤ p i) (prob : ∑ i,p i=1) (w : I → Actual G → ℝ)
    (nonneg : ∀ i c, 0 ≤ w i c)
    (unit : ∀ i e, (∑ c, if e ∈ c.val then w i c else 0) = 1)
    (char : ∀ i χ, Character G χ → NontrivialCharacter G χ →
      1 ≤ ∑ c, if χ c.val ≠ 0 then w i c else 0) :
    (∀ c, 0 ≤ ∑ i,p i*w i c) ∧
    (∀ e, (∑ c, if e ∈ c.val then ∑ i,p i*w i c else 0) = 1) ∧
    (∀ χ, Character G χ → NontrivialCharacter G χ →
      1 ≤ ∑ c, if χ c.val ≠ 0 then ∑ i,p i*w i c else 0) := by
  have mass (test : Actual G → Prop) [DecidablePred test] :
      (∑ c, if test c then ∑ i,p i*w i c else 0) =
      ∑ i,p i*(∑ c,if test c then w i c else 0) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    by_cases hc : test c <;> simp [hc]
  refine ⟨fun c => sum_nonneg (fun i _ => mul_nonneg (positive i) (nonneg i c)), ?_, ?_⟩
  · intro e
    rw [mass (fun c => e∈c.val)]
    simp only [unit,mul_one,prob]
  · intro χ lc nc
    rw [mass (fun c => χ c.val ≠ 0)]
    calc
      1 = ∑ i,p i*1 := by simp [prob]
      _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (char i χ lc nc) (positive i))

end
end DistinctCycleLengths.V2.TwoState.Hull.EvenPartition
