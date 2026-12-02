module
public import DistinctCycleLengths.CentroidRimBudget
public import DistinctCycleLengths.CentroidSpokePaths
public import DistinctCycleLengths.CentroidBasePairs
public import DistinctCycleLengths.CentroidPairMass

/-! The rank lost and the number of retained station paths at a large
simple rigid centroid, for its actual expanded network and source cycles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh SimpleGraph
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} {G : Edges m n} (F : Skeleton) (v : Fin F.n)
variable {B W : ApexLabels F.graph v → Type*} [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
variable (N : (i : ApexLabels F.graph v) → B i → External (W i) × External (W i))
variable (iso : EndpointIso (expand (rim F v) N) G)

include iso in
theorem large_rim_counts (H : DeletionInputs) (max : F.graph.degree v=RigidApex.maxDegree F.graph)
    (hN : ∀ i,Whole (N i)) (nl : ∀ i e,(N i e).1 ≠ (N i e).2)
    (bic : ∀ i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ)
    (big : 3≤m+1-n) (half : ∀ i,2*labelledRank (N i) ≤ labelledRank G-1)
    (K : ℝ) (K0 : 0≤K) (cap : ((cycles G).card:ℝ)≤K*((m+1-n:ℕ):ℝ)^2)
    (large : 1024*(K+64000*K+1) ≤ (sizeRank F.graph:ℝ)) :
    (apexNumber F.graph:ℝ)≤64000*K ∧
    (∑ e : (Deleted F.graph v).edgeSet, ((labelledRank (N (.inl e))):ℝ)) ≤ 16*K ∧
    (∑ i : F.graph.neighborSet v, ((terminalPaths N (.inr i)).card:ℝ)) ≤ 8*K*(m+1-n:ℕ) := by
  let b := m+1-n
  let a := apexNumber F.graph
  let s := sizeRank F.graph
  let Y := Deleted F.graph v
  let r (i : ApexLabels F.graph v) := Fintype.card (B i)+1-Fintype.card (External (W i))
  let u := ∑ e : Y.edgeSet,r (.inl e)
  let q := (allCycles (expand (rim F v) N)).card
  let p (i : F.graph.neighborSet v) := (terminalPaths N (.inr i)).card
  let y (i : F.graph.neighborSet v) := r (.inr i)+1
  let z := ∑ i,y i
  let D := Fintype.card (F.graph.neighborSet v)
  have rankN (i) : (r i:ℤ)=labelledRank (N i) := netrank_nat (N i) (hN i)
  have balanced (i) : 2*r i≤b-1 := by
    have hi := half i
    rw [← rankN,labelled_source_rank big] at hi
    dsimp [b];omega
  have paths (i) : r i+1 ≤ (terminalPaths N i).card := network_terminal_count (N i) (by simp) (hN i) (nl i) (bic i)
  have total : b=s+∑ i,r i := by
    have h := iso.rank_eq
    rw [rank_expansion,rim_rank,labelled_source_rank big] at h
    simp_rw [←rankN] at h
    exact_mod_cast h.symm
  have upper : (q:ℝ)≤K*(b:ℝ)^2 := (Nat.cast_le.mpr (output_cycle_count iso)).trans cap
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have apos : 0≤(a:ℝ) := Nat.cast_nonneg _
  have sa : a*b^2 ≤ 64000*q := by
    obtain ⟨pair,raw⟩ := rim_counts F v H
    exact centroid_bound _ N r paths a s b pair raw total (fun i => (balanced i).trans (Nat.sub_le ..))
  have ab : (a:ℝ)≤64000*K := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos bp)).mp
    have cast : (a:ℝ)*b^2≤64000*(q:ℝ) := by exact_mod_cast sa
    nlinarith only [cast,upper]
  have required : 1024*(K+(a:ℝ)+1)≤s := by linarith
  have s0 : 0<(s:ℝ) := by linarith
  have sb : (s:ℝ)≤b := by exact_mod_cast (show s≤b by omega)
  have apos2 : 2*a≤s := by exact_mod_cast (show 2*(a:ℝ)≤s by linarith)
  have lower (e : Y.edgeSet) (j : ApexLabels F.graph v) (ne : .inl e≠j) :
      s-2*a ≤ (cyclePairs (rim F v) (.inl e) j).card := base_pair_bound F v H max e j ne
  have rawTwo : (s-2*a)*(∑ e : Y.edgeSet,r (.inl e)*(∑ j∈univ.erase (.inl e),r j)) ≤ 2*q := by
    let S := (univ : Finset Y.edgeSet).map (Function.Embedding.inl : Y.edgeSet ↪ ApexLabels F.graph v)
    have q2 := marked_network_pairs (rim F v) N r paths S (s-2*a) (by
      intro i hi j ne
      obtain ⟨e,_,rfl⟩ := mem_map.mp hi
      exact lower e j ne)
    rw [show (∑ x∈S,r x*(∑ j∈univ.erase x,r j)) = _ from sum_map ..] at q2
    exact q2
  have btotal : (b:ℝ) = (s:ℝ)+ ∑ i,(r i:ℝ) := by exact_mod_cast total
  have ctwo := (Nat.cast_le (α:=ℝ)).mpr rawTwo
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_sub apos2,Nat.cast_ofNat] at ctwo
  have others (e : Y.edgeSet) : (b:ℝ)/2-s ≤ ∑ j∈univ.erase (.inl e),(r j:ℝ) := by
    have f := sum_erase_add (s:=univ) (fun j => (r j:ℝ)) (mem_univ (.inl e))
    have small : 2*(r (.inl e):ℝ) ≤ b := by exact_mod_cast (balanced (.inl e)).trans (Nat.sub_le ..)
    linarith
  have sumOther := sum_le_sum (s:=(univ : Finset Y.edgeSet)) (fun e _ =>
    mul_le_mul_of_nonneg_left (others e) (Nat.cast_nonneg (r (.inl e))))
  rw [← sum_mul,← Nat.cast_sum] at sumOther
  have two : ((s:ℝ)-2*a)*u*((b:ℝ)/2-s) ≤ 2*q := by
    have gt : 0≤(s:ℝ)-2*a := by linarith
    nlinarith only [ctwo,mul_le_mul_of_nonneg_left sumOther gt]
  have yd : VertexConnectivity Y 2 := vertexConnectivity_delete (k:=2) F.graph F.rigid v
  have site : Function.Injective (apexSite F.graph v) := fun _ _ eq => Subtype.ext (congrArg (fun w : Off v => w.val) eq)
  have triple : (1+u)*pairMass p ≤ q := two_spoke_choices Y (apexSite F.graph v) site yd N _ (fun e => paths (.inl e))
  have tripleR : (1+(u:ℝ))*(pairMass p:ℝ) ≤ (q:ℝ) := by exact_mod_cast triple
  have dd : s+1=a+D := by
    have vdeg := rank_ge_degree F.graph F.rigid v
    rw [rank_eq_cast F.graph F.rigid,max] at vdeg
    dsimp [D,a,s]
    rw [F.graph.card_neighborSet_eq_degree,max]
    unfold apexNumber
    omega
  have ddR : (s:ℝ)+1=a+(D:ℝ) := by exact_mod_cast dd
  have dlow : (s:ℝ)/2 ≤ D-1 := by linarith
  have dc : (s:ℝ)/2 ≤ D := by linarith
  have floor := pair_mass_floor p (fun i => (show 1≤r (.inr i)+1 by omega).trans (paths (.inr i)))
  change (D:ℝ)*(D-1)≤2*(pairMass p:ℝ) at floor
  have pair0 : 0≤(pairMass p:ℝ) := Nat.cast_nonneg _
  have first : ((s:ℝ)/2)^2*u ≤ 2*q := by
    have square := mul_le_mul dc dlow (by linarith : 0≤(s:ℝ)/2) (Nat.cast_nonneg D)
    have cmp : ((s:ℝ)/2)^2 ≤ 2*(pairMass p:ℝ) := by nlinarith only [square,floor]
    nlinarith only [mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg (α:=ℝ) u),tripleR,pair0]
  have pre := preliminary_rim_bound K0 apos (Nat.cast_nonneg (α:=ℝ) u) sb required upper first two
  have mass : b+D = s+u+z := by
    have Z : z=(∑ i : F.graph.neighborSet v,r (.inr i))+D := by simp [z,y,D,sum_add_distrib]
    rw [Fintype.sum_sum_type] at total
    change b = s+(u+∑ i : F.graph.neighborSet v,r (.inr i)) at total
    omega
  have mass' : (b:ℝ)+D = (s:ℝ)+u+z := by exact_mod_cast mass
  have pathTotal : (z:ℝ) ≤ (∑ i,(p i:ℝ)) := by
    exact_mod_cast sum_le_sum (s:=univ) (fun i _ => (paths (.inr i)))
  have gap := pair_mass_gap p y (fun i => paths (.inr i)) b (fun i => by
    have := balanced (.inr i);dsimp [y];omega)
  have zy : (∑ i,(y i:ℝ))=(z:ℝ) := (Nat.cast_sum ..).symm
  rw [zy] at gap
  have net := final_rim_bound K0 apos (Nat.cast_nonneg (α:=ℝ) u) sb required upper pre
    (show (z:ℝ)=b+1-a-u by linarith) pathTotal gap tripleR
  refine ⟨ab,?_,net.2⟩
  simp_rw [←rankN,Int.cast_natCast]
  exact_mod_cast net.1

end DistinctCycleLengths.Structure
