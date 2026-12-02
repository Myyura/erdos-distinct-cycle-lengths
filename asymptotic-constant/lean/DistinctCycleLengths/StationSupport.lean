module
public import DistinctCycleLengths.TreeStationCircuits

/-! A cycle in a station component uses private edges of at most two stations. -/

@[expose] public section
namespace DistinctCycleLengths.TwoTrees
open Finset Mesh.EarCount Mesh.Subdivision
open scoped Classical
variable {A V I : Type*} {B W : I → Type*}
variable (tree : A → V × V) (site : I → V)
variable (station : (i : I) → B i → External (W i) × External (W i))
variable [DecidableEq I]

private def localPotential (j : I) (x : OutV V W → ZMod 2) : OutV V W → ZMod 2
  | .inl _ => 0
  | .inr e => if e.1 = j then x (.inr e) + x (.inl (some (site j))) else 0

private theorem local_other (j i : I) (h : i ≠ j) (p : External (W i)) (x : OutV V W → ZMod 2) :
    localPotential site j x (outPort site i p) = 0 := by
  rcases p with b|w
  · cases b <;> rfl
  · simp [outPort,localPotential,h]

private theorem local_same (j : I) (p : External (W j)) (x : OutV V W → ZMod 2)
    (h : outPort site j p ≠ .inl none) :
    localPotential site j x (outPort site j p) = x (outPort site j p) + x (.inl (some (site j))) := by
  rcases p with b|w
  · cases b <;> simp_all [localPotential,outPort,ZModModule.add_self]
  · simp [outPort,localPotential]

private def takes (j : I) : OutE A B → Prop
  | .inl _ => False
  | .inr e => e.1 = j

private theorem isolate {S : Finset (OutE A B)} (ev : Circulation (collapsed tree site station) S)
    (j : I) (noHub : ∀ e ∈ S.toRight, e.1 = j →
      outPort site e.1 (station e.1 e.2).1 ≠ .inl none ∧
      outPort site e.1 (station e.1 e.2).2 ≠ .inl none) :
    Circulation (collapsed tree site station) (S.filter (takes j)) := by
  classical
  intro x
  have eq := ev (localPotential site j x)
  rw [moment,sum_filter]
  rw [moment] at eq
  apply Eq.trans _ eq
  refine sum_congr rfl fun e he => ?_
  cases e with
  | inl a => simp [takes,collapsed,onEnds,localPotential]
  | inr z =>
    rcases z with ⟨i,b⟩
    by_cases h : i=j
    · subst i
      obtain ⟨h₁,h₂⟩ := noHub ⟨j,b⟩ (mem_toRight.mpr he) rfl
      simp only [takes,ite_true,collapsed,onEnds,local_same site j _ x h₁,local_same site j _ x h₂]
      have z := ZModModule.add_self (x (.inl (some (site j))))
      abel_nf at z ⊢
      rw [z,zero_add]
    · simp [takes,h,collapsed,onEnds,local_other site j _ h]

variable [DecidableEq V] [∀ i, DecidableEq (W i)]
private def atHub (e : Private B) : Prop :=
  outPort site e.1 (station e.1 e.2).1 = .inl none ∨ outPort site e.1 (station e.1 e.2).2 = .inl none

private theorem hub_count (S : Finset (OutE A B)) :
    (S.toRight.filter (atHub site station)).card ≤ degree (collapsed tree site station) S (.inl none) := by
  classical
  conv_rhs => rw [← toLeft_disjSum_toRight (u := S)]
  rw [card_filter]
  simp [degree,sum_disjSum,collapsed,onEnds,-sum_boole]
  apply sum_le_sum
  intro e _
  rcases e with ⟨i,b⟩
  by_cases h : outPort site i (station i b).1 = .inl none <;>
    by_cases h' : outPort site i (station i b).2 = .inl none <;> simp [atHub,h,h']

variable [Fintype A] [Fintype V] [Fintype I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]

/-- Each occupied station either contains the entire cycle or contributes
an incidence at the hub. A simple cycle has at most two such incidences. -/
theorem occupied_station_count {S : Finset (OutE A B)} (h : Circuit (collapsed tree site station) S) :
    (S.toRight.image Sigma.fst).card ≤ 2 := by
  classical
  let occupied := S.toRight.image Sigma.fst
  let touched := (S.toRight.filter (atHub site station)).image Sigma.fst
  by_cases sub : occupied ⊆ touched
  · have cap := ((abstract_circuit_iff ..).mp h).2 (.inl none)
    exact (card_le_card sub).trans (card_image_le.trans ((hub_count tree site station S).trans (by omega)))
  obtain ⟨j,hj,unseen⟩ := not_subset.mp sub
  obtain ⟨e,he,ej⟩ := mem_image.mp hj
  have free (a) (ha : a ∈ S.toRight) (aj : a.1=j) :
      outPort site a.1 (station a.1 a.2).1 ≠ .inl none ∧ outPort site a.1 (station a.1 a.2).2 ≠ .inl none := by
    apply not_or.mp
    exact fun hit => unseen (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hit⟩,aj⟩)
  have ne : (S.filter (takes j)).Nonempty := ⟨.inr e, mem_filter.mpr ⟨mem_toRight.mp he,ej⟩⟩
  have eq := (h.2.2 _ (filter_subset ..) (isolate tree site station h.2.1 j free)).resolve_left ne.ne_empty
  have one : occupied ⊆ {j} := by
    rintro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have mem : Sum.inr b ∈ S.filter (takes j) := eq.symm ▸ mem_toRight.mp hb
    exact mem_singleton.mpr (mem_filter.mp mem).2
  exact (card_le_card one).trans (by simp)

end DistinctCycleLengths.TwoTrees
