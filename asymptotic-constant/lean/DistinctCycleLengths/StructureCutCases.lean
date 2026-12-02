module
public import DistinctCycleLengths.StructureRimBound

/-! Separating the geometric centroid cases from the analytic cutoff interface. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.Subdivision MetricTrees
open scoped Classical
variable {m n : ℕ} {G : Edges m n}

def CutWithLoss (G : Edges m n) (K : ℤ) : Prop :=
  ∃ P R : Part G, Disjoint P.edges R.edges ∧ P.edges ∪ R.edges=univ ∧
    3*P.rank ≤ 2*(m+1-n : ℕ) ∧ 3*R.rank ≤ 2*(m+1-n : ℕ) ∧
    (m+1-n : ℕ)-K ≤ P.rank+R.rank

def CutWithEstimate (G : Edges m n) : Prop := ∃ K : ℤ,CutWithLoss G K ∧
    (K:ℝ) ≤ 256000*(1+((cycles G).card:ℝ)/(m+1-n : ℕ)^2)

theorem bounded_case {K : ℤ} (h : K≤3) (cut : CutWithLoss G K) : CutWithEstimate G := by
  refine ⟨K,cut,?_⟩
  have non : (0:ℝ) ≤ ((cycles G).card:ℝ)/(m+1-n : ℕ)^2 := by positivity
  have hh : (K:ℝ) ≤ 3 := by exact_mod_cast h
  linarith

theorem dense_case (a : ℕ) (big : 3≤m+1-n) (h : a*(m+1-n)^2 ≤ 64000*(cycles G).card)
    (cut : CutWithLoss G (4*(a:ℤ)+2)) : CutWithEstimate G := by
  let b := m+1-n
  let q := (cycles G).card
  have posN : 0<b := by dsimp [b];omega
  have pos : 0 < (b:ℝ)^2 := by positivity
  have hq : (a:ℝ)*(b:ℝ)^2 ≤ 64000*(q:ℝ) := by exact_mod_cast h
  have amax := (le_div_iff₀ pos).mpr hq
  rw [mul_div_assoc] at amax
  refine ⟨_,cut,?_⟩
  push_cast
  change 4*(a:ℝ)+2 ≤ 256000*(1+(q:ℝ)/(b:ℝ)^2)
  linarith

theorem small_view_case (C : CentroidView G) (small : Fintype.card C.verts ≤ 3)
    (big : 3≤m+1-n) : CutWithEstimate G := by
  classical
  have half (i) : 2*(Fintype.card (C.B i)+1-Fintype.card (External (C.W i))) ≤ m+1-n-1 := by
    have h := C.balanced i
    rw [←netrank_nat (C.net i) (C.netWhole i),labelled_source_rank big] at h
    omega
  have core : Whole C.graph := by simpa [Whole,alive] using C.bico none
  have cuts := small_centroid_cut C.graph C.net C.output.edge C.output.vertex core C.netWhole small big half
  dsimp only at cuts
  rw [C.output.labelled_eq] at cuts
  exact bounded_case (le_refl 3) cuts

variable {J X : Type} (k : J → X × X)

def LightOutput : Prop :=
  ∀ {B W : J → Type} [∀ j,Fintype (B j)] [∀ j,Fintype (W j)]
    (N : (j : J) → B j → External (W j) × External (W j)),
    EndpointIso (expand k N) G → (∀ i,Whole (N i)) → (∀ i e,(N i e).1 ≠ (N i e).2) →
    (∀ i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ) →
    (∀ i,2*labelledRank (N i) ≤ labelledRank G-1) → CutWithEstimate G

theorem rim_light_output_from_pairs (F : Skeleton) (v : Fin F.n) (H : ApexInputs)
    (max : F.graph.degree v=RigidApex.maxDegree F.graph) (big : 3≤m+1-n) :
    LightOutput (G := G) (rim F v) := by
  intro B W fB fW N iso hc hl hb light
  obtain ⟨P,R,d,c,l,r,loss,count⟩ :=
    light_rim_cut_from_pairs F v N iso H max big hc hl hb light
  exact dense_case _ big count ⟨P,R,d,c,l,r,loss⟩

theorem rim_light_output (F : Skeleton) (v : Fin F.n) (H : DeletionInputs)
    (max : F.graph.degree v=RigidApex.maxDegree F.graph) (big : 3≤m+1-n) :
    LightOutput (G := G) (rim F v) :=
  rim_light_output_from_pairs F v H.apexInputs max big

variable (C : CentroidView G) (D : Bundling C.graph k)

include D in
theorem grouped_case (handle : LightOutput (G := G) k)
    (big : 3≤m+1-n) (full : spans G univ) : CutWithEstimate G := by
  classical
  by_cases light : ∀ i,2*labelledRank (D.grouped C.net i) ≤ labelledRank G-1
  · exact handle (D.grouped C.net) ((D.groupedIso C.net).trans C.output)
      (D.grouped_whole C.net C.netWhole) (D.grouped_noloop C.net C.netNonloop)
      (D.grouped_closed C.net C.netWhole C.netBico) light
  · push Not at light
    obtain ⟨j,heavy⟩ := light
    exact bounded_case (by decide : (2:ℤ)≤3) (heavy_parallel_cut C D big full j heavy)

end DistinctCycleLengths.Structure
