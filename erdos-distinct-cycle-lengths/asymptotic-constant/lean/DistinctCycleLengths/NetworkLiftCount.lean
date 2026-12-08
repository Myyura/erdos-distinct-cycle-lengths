module
public import DistinctCycleLengths.NetworkCycleLift

/-! Counting independent path lifts, including all one-edge and two-edge
variations. The path choice in every occupied network can be recovered from the
expanded edge labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset Mesh.Subdivision TwoTrees
open scoped Classical
variable {I X : Type*} {B W : I → Type*} [DecidableEq X] [DecidableEq I] [∀ i, DecidableEq (W i)]
variable [Fintype I] [∀ i,Fintype (B i)]
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))

def allCycles {A V : Type*} [Fintype A] [DecidableEq V] (H : A → V × V) : Finset (Finset A) :=
  univ.filter (Cycle H)
def terminalPaths (i : I) : Finset (Finset (B i)) := univ.filter (PathSet (N i) (.inl false) (.inl true))

private abbrev Options (s : Finset I) := (i : ↥s) → ↥(terminalPaths N i.val)
private abbrev Lifts (source : Finset (Finset I)) := (s : ↥source) × Options N s.val
private def choiceRow {s : Finset I} (a : Options N s) (i : I) : Finset (B i) :=
  if h : i ∈ s then (a ⟨i,h⟩).val else ∅
omit [Fintype I] in
private theorem chosen {s : Finset I} (a : Options N s) {i : I} (h : i ∈ s) :
    PathSet (N i) (.inl false) (.inl true) (choiceRow N a i) := by
  simpa only [choiceRow,h,dite_true] using (mem_filter.mp (a ⟨i,h⟩).property).2

private def liftChoice {source : Finset (Finset I)} (z : Lifts N source) : Finset (Private B) :=
  z.1.val.sigma (choiceRow N z.2)

omit [Fintype I] in
private theorem recover_skeleton {source : Finset (Finset I)} (z : Lifts N source) :
    (liftChoice N z).image Sigma.fst = z.1.val := by
  ext i
  constructor
  · rintro hi
    obtain ⟨⟨j,f⟩,hf,rfl⟩ := mem_image.mp hi
    exact (mem_sigma.mp hf).1
  · intro hi
    obtain ⟨b,hb⟩ := (chosen N z.2 hi).1.1
    exact mem_image.mpr ⟨⟨i,b⟩,mem_sigma.mpr ⟨hi,hb⟩,rfl⟩

omit [Fintype I] in
private theorem lift_inj (source : Finset (Finset I)) : Function.Injective (liftChoice N (source := source)) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ eq
  have st : s=t := Subtype.ext ((recover_skeleton N ⟨s,a⟩).symm.trans
    ((congrArg (Finset.image Sigma.fst) eq).trans (recover_skeleton N ⟨t,b⟩)))
  subst t
  suffices a=b by subst b; rfl
  funext i
  apply Subtype.ext
  ext f
  have iff := Finset.ext_iff.mp eq ⟨i.val,f⟩
  simpa only [liftChoice, mem_sigma,choiceRow,i.property,dite_true,true_and] using iff

omit [Fintype I] in
private theorem count_lifts (source : Finset (Finset I)) (target : Finset (Finset (Private B)))
    (valid : ∀ s ∈ source, ∀ p : (i : I) → Finset (B i),
      (∀ i ∈ s, PathSet (N i) (.inl false) (.inl true) (p i)) → s.sigma p ∈ target) :
    (∑ s ∈ source, ∏ i ∈ s, (terminalPaths N i).card) ≤ target.card := by
  classical
  let f (z : Lifts N source) : ↥target := ⟨liftChoice N z,
    valid _ z.1.property _ (fun _ hi => chosen N z.2 hi)⟩
  have h := Fintype.card_le_of_injective f (fun _ _ eq => lift_inj N source (congrArg Subtype.val eq))
  simp only [Lifts,Options,Fintype.card_sigma,Fintype.card_pi,Fintype.card_coe] at h
  rw [←Finset.sum_attach]
  convert h using 1
  apply sum_congr rfl
  intro s _
  rw [←Finset.prod_attach]
  rfl

theorem count_path_lifts : (∑ s ∈ allCycles g, ∏ i ∈ s, (terminalPaths N i).card) ≤
    (allCycles (expand g N)).card :=
  count_lifts N _ _ fun s hs p paths => mem_filter.mpr ⟨mem_univ _,
    expand_cycle g N s p (mem_filter.mp hs).2 paths⟩

def allPaths {A V : Type*} [Fintype A] [DecidableEq V] (H : A → V × V) (u v : V) :
    Finset (Finset A) := univ.filter (PathSet H u v)

theorem count_open_lifts (u v : X) :
    (∑ s ∈ allPaths g u v, ∏ i ∈ s, (terminalPaths N i).card) ≤
      (allPaths (expand g N) (.inl u) (.inl v)).card :=
  count_lifts N _ _ fun s hs p paths => mem_filter.mpr ⟨mem_univ _,
    expand_path g N s p (mem_filter.mp hs).2 paths⟩

theorem count_skeleton (p : ∀ i, (terminalPaths N i).Nonempty) :
    (allCycles g).card ≤ (allCycles (expand g N)).card := by
  have h := count_path_lifts g N
  calc
    _ = ∑ _ ∈ allCycles g, 1 := by simp
    _ ≤ _ := sum_le_sum fun s _ => Nat.succ_le_of_lt (Finset.prod_pos (fun i _ => (p i).card_pos))
    _ ≤ _ := h

omit [Fintype I] in
private theorem sum_variations (n : I → ℕ) (h : ∀ i, n i + 1 ≤ (terminalPaths N i).card)
    (sets source : Finset (Finset I)) :
    (∑ t ∈ sets, (source.filter (fun s => t ⊆ s)).card * ∏ i ∈ t,n i) ≤
      ∑ s ∈ source, ∏ i ∈ s,(terminalPaths N i).card := by
  classical
  calc
    _ = ∑ t ∈ sets, ∑ s ∈ source, (if t ⊆ s then ∏ i ∈ t,n i else 0) := by
      apply sum_congr rfl
      intro t ht
      rw [←sum_filter]
      simp
    _ = ∑ s ∈ source, ∑ t ∈ sets, (if t ⊆ s then ∏ i ∈ t,n i else 0) := sum_comm
    _ ≤ ∑ s ∈ source, ∏ i ∈ s,(n i+1) := by
      apply sum_le_sum
      intro s _
      rw [←sum_filter,prod_add_one]
      apply sum_le_sum_of_subset
      intro t ht
      exact mem_powerset.mpr (mem_filter.mp ht).2
    _ ≤ _ := sum_le_sum (fun s _ => prod_le_prod (fun i _ => h i))

/-- Any chosen set of changed skeleton edges contributes the product
of its numbers of nonreference terminal paths. -/
theorem count_variations (n : I → ℕ) (h : ∀ i, n i + 1 ≤ (terminalPaths N i).card)
    (sets : Finset (Finset I)) :
    (∑ t ∈ sets, ((allCycles g).filter (fun s => t ⊆ s)).card * ∏ i ∈ t,n i) ≤
      (allCycles (expand g N)).card :=
  (sum_variations N n h sets _).trans (count_path_lifts g N)

/-- Keeping all reference paths or varying exactly one child gives
the local rigid-node bound used by the rooted path budget. -/
theorem count_open_first_variations (u v : X) (n : I → ℕ)
    (h : ∀ i, n i+1 ≤ (terminalPaths N i).card) :
    (allPaths g u v).card + ∑ i, ((allPaths g u v).filter (fun s => i ∈ s)).card*n i ≤
      (allPaths (expand g N) (.inl u) (.inl v)).card := by
  classical
  let singles := (univ : Finset I).map ⟨_,Finset.singleton_injective⟩
  have empty : (∅ : Finset I) ∉ singles := by simp [singles]
  have bound := (sum_variations N n h (insert ∅ singles) (allPaths g u v)).trans (count_open_lifts g N u v)
  simpa [sum_insert empty,singles,singleton_subset_iff] using bound

end DistinctCycleLengths.RigidApex
