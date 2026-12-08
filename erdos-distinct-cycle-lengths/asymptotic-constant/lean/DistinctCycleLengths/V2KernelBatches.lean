module
public import DistinctCycleLengths.V2KernelTable

/-! The graph tables can be verified in short consecutive groups. Loads
and intercepts add, and ascending cycle masks certify distinctness. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh
noncomputable section

def listLoad {m n} (rs : List (KRow m n)) (s : Fin 2) (e : Fin m) :=
  (rs.map (fun r => if e∈r.edges then (pairOf r.prices (stateIndex s)).1 else (0:ℚ))).sum

def listHeight {m n} (rs : List (KRow m n)) (s : Fin 2) :=
  (rs.map (fun r => (pairOf r.prices (stateIndex s)).2)).sum

def edgeKey {m} (S : Finset (Fin m)) : ℕ := ∑ i∈S, 2^i.val

theorem listLoad_append {m n} (rs qs : List (KRow m n)) (s e) :
    listLoad (rs++qs) s e = listLoad rs s e + listLoad qs s e := by simp [listLoad]

theorem listHeight_append {m n} (rs qs : List (KRow m n)) (s) :
    listHeight (rs++qs) s = listHeight rs s + listHeight qs s := by simp [listHeight]

private theorem sum_list {T : Type} (rs : List T) (f : T → ℚ) :
    (∑ i : Fin rs.length, f rs[i]) = (rs.map f).sum := by
  rw [←Fin.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map rs f)

theorem batched_payment {m n} (G : Edges m n) (P : ℕ → QR) (hu : ∀ i, Usable (pairOf (P i)))
    (rs : List (KRow m n)) (ok : rs.all (KRow.valid G P)=true)
    (ordered : StrictMono (fun i : Fin rs.length => edgeKey rs[i].edges))
    (load : ∀ s e, listLoad rs s e=1)
    (pay : 2*((m:ℚ)-n+1) ≤ ∑ s, cellMass s * listHeight rs s) :
    Coverage G stateMass kernelPaying := by
  apply physical_table G P hu (fun i : Fin rs.length => rs[i])
  · exact fun i => List.all_eq_true.mp ok _ (List.getElem_mem _)
  · intro i j eq; exact ordered.injective (congrArg edgeKey eq)
  · intro s e
    exact (sum_list rs (fun r => if e∈r.edges then (pairOf r.prices (stateIndex s)).1 else 0)).trans (load s e)
  · unfold rowHeight
    have eq (s : Fin 2) := sum_list rs (fun r => (pairOf r.prices (stateIndex s)).2)
    simpa only [eq,listHeight] using pay

end
end DistinctCycleLengths.V2.TwoState.Hull
