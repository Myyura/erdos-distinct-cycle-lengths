module
public import DistinctCycleLengths.V2XorCatalogue
public import DistinctCycleLengths.V2K14FixedRow
import all DistinctCycleLengths.CertificateGraphs

/-! An edge-labelled topology fingerprint and its complete set of cycle
masks. Rows with identical fingerprints share one topological verification. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph
open Finset Mesh V2XorCatalogue V2CutCatalogue

def layout {m n} (G : Edges m n) : ℕ × List (ℕ × ℕ) :=
  (n, List.ofFn (fun i => ((G i).1.val, (G i).2.val)))

def MaskList {m n} (G : Edges m n) (ms : List ℕ) : Prop :=
  (ms.map (decode m)).toFinset = Mesh.cycles G

theorem transfer {m n p q} (G : Edges m n) (H : Edges p q) (same : layout G = layout H)
    (ms : List ℕ) (full : MaskList G ms) : MaskList H ms := by
  have vertices : n = q := congrArg Prod.fst same
  have edges : m = p := by simpa [layout] using congrArg (fun t => t.2.length) same
  subst q
  subst p
  have same_edges := congrArg Prod.snd same
  change List.ofFn (fun i : Fin m => ((G i).1.val,(G i).2.val)) =
    List.ofFn (fun i : Fin m => ((H i).1.val,(H i).2.val)) at same_edges
  have eqn : G = H := by
    funext i
    have h := congrFun (List.ofFn_inj.mp same_edges) i
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  exact eqn ▸ full

structure Layout where
  lastVertex : ℕ
  endpoints : List (ℕ × ℕ)
  deriving DecidableEq

def Layout.graph (g : Layout) : Edges g.endpoints.length (g.lastVertex+1) := fun i =>
  (⟨g.endpoints[i].1 % (g.lastVertex+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,
   ⟨g.endpoints[i].2 % (g.lastVertex+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)

def sides {m n} (masks : List ℕ) (e : Fin m) : Finset (Fin n) :=
  decode n ((masks[e.val]?).getD 0)

def tree {m} (k : ℕ) := (univ : Finset (Fin m)).filter (fun e => e.val < k)

end DistinctCycleLengths.V2MaskGraph
