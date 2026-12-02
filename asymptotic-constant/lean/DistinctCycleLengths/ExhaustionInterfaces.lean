module

public import DistinctCycleLengths.ExhaustionFamily

/-! Inputs of the exhaustion induction: the station decomposition of Lemma
4.6 and the packing of tight tree families of Lemma 4.9. Both refer to the
actual station decorations and Borel measures of the source sequence. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Finset MeasureTheory MetricFamily Mesh Filter Stations
open scoped Classical Topology
noncomputable section
structure Decorated where
  carrier : Family
  data : Decoration carrier.model

def Tight (s : ℕ → Decorated) := ∀ ε : ℝ,0<ε → ∃ H : ℕ,∀ h≥H, ∀ᶠ j : ℕ in atTop,
    (s j).data.stationTail h ≤ ε ∧ (s j).data.backgroundTail h ≤ ε

def Decorated.join (a b : Decorated) : Decorated where
  carrier := a.carrier.join b.carrier
  data := (a.data.join b.data).reindex _

theorem Decorated.join_tails (a b : Decorated) (h : ℕ) :
    (a.join b).data.stationTail h=a.data.stationTail h+b.data.stationTail h ∧
    (a.join b).data.backgroundTail h=a.data.backgroundTail h+b.data.backgroundTail h := by
  have r := (a.data.join b.data).reindex_tails (Fintype.equivFin (Fin a.carrier.size ⊕ Fin b.carrier.size)).symm h
  have j := a.data.join_tails b.data h
  exact ⟨r.1.trans j.1,r.2.trans j.2⟩

theorem Tight.comp {s : ℕ → Decorated} (h : Tight s) {φ : ℕ→ℕ} (go : Tendsto φ atTop atTop) : Tight (s ∘ φ) := by
  intro ε ep; obtain ⟨H,tail⟩ := h ε ep
  exact ⟨H,fun h high => go.eventually (tail h high)⟩

theorem Tight.join {s t : ℕ → Decorated} (hs : Tight s) (ht : Tight t) : Tight (fun j => (s j).join (t j)) := by
  intro ε ep
  obtain ⟨S,left⟩ := hs _ (half_pos ep)
  obtain ⟨T,right⟩ := ht _ (half_pos ep)
  refine ⟨max S T,?_⟩; intro h hh
  filter_upwards [left h ((le_max_left ..).trans hh),right h ((le_max_right ..).trans hh)] with j l r
  obtain ⟨a,b⟩ := (s j).join_tails (t j) h
  exact ⟨a.le.trans (by linarith only [l.1,r.1]),b.le.trans (by linarith only [l.2,r.2])⟩

/-- The subsequence and its decorated output from the structural lemma. -/
def Structure46 : Prop := ∀ (κ R M : ℝ),0<κ → ∀ S : ℕ→Family,
  (∀ j, (S j).Blocks ∧ (S j).cycles≤volume ∧ (S j).rank≤R ∧ (S j).cost≤M ∧
    ∀ i, ((S j).count i:ℝ) ≤ κ*((S j).blockRank i:ℝ)^2) →
  ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ H : ℕ→Decorated, Tight H ∧
    (∀ j,(H j).carrier.cycles≤(S (φ j)).cycles ∧ (H j).carrier.rank≤(S (φ j)).rank ∧ (H j).carrier.cost≤(S (φ j)).cost) ∧
    ∀ ε : ℝ,0<ε → ∀ᶠ j : ℕ in atTop,(S (φ j)).rank-(H j).carrier.rank≤ε

/-- The mesh-test constants are chosen after the uniform packing loss A₂. -/
def Packets49 : Prop := ∀ R M : ℝ,0<R→0<M→∃ A₂ : ℝ,0≤A₂ ∧
  ∀ δ c B : ℝ,0<δ→0<c→0<B→∀ S : ℕ→Decorated,Tight S →
    (∀ j,(S j).carrier.cycles≤volume ∧ (S j).carrier.rank≤R ∧ (S j).carrier.cost≤M) →
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    ∃ H : Family,H.Ready k δ c B ∧ H.cycles≤(S (φ j)).carrier.cycles ∧
      (S (φ j)).carrier.profit-(A₂+1)/k ≤ H.profit

end
end DistinctCycleLengths.Exhaustion
