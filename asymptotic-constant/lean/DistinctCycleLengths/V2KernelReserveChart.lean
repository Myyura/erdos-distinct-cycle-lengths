module
public import DistinctCycleLengths.V2KernelReserveRows
public import DistinctCycleLengths.V2C8Raw
public import DistinctCycleLengths.V2DiagonalDiagrams
import all DistinctCycleLengths.V2C8RawPayment

/-! A fundamental-cycle chart uses the original physical edge order.
The existing metric certificate also supplies the cycle geometry,
distinct masks and unit edge loads to the finite reserve theorem. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
open Finset Mesh Mesh.EarCount Mesh.Subdivision V2CutCatalogue V2XorCatalogue V2C8Raw
open Kernels Kernels.DiagonalScalar
set_option backward.isDefEq.respectTransparency false

def Chart.shore (a : Chart) (m n : ℕ) (e : Fin m) := decode n (a.sides[e.val]?.getD 0)

def Chart.topology {m n : ℕ} (a : Chart) (G : Edges m n) : Bool :=
  let cs := a.indices m
  let t := cs.toFinsetᶜ
  let fs := a.basis m
  decide cs.Nodup && decide (isolates G t (a.shore m n)) &&
    fs.all (fun p => decide (∀ v,boundary G (decode m p.2) v=0) && decide (decode m p.2 \ t={p.1})) &&
    cs.all (fun e => decide (e∈fs.map Prod.fst))

def checked {m n : ℕ} (G : Edges m n) (a : Chart) (d : ℕ) (rs : List (ℕ × ℕ)) : Bool :=
  a.topology G && rs.all (massOK d) && Walsh.good (a.indices m) d rs && scoreOK m n d rs

theorem checked_reserve {m n : ℕ} (G : Edges m n) (a : Chart) (d : ℕ) (rs : List (ℕ × ℕ))
    (ok : checked G a d rs) (hd : 0<d)
    (valid : ∀ i : Fin rs.length,Circuit G (decode m rs[i].1))
    (unique : Function.Injective (fun i : Fin rs.length => decode m rs[i].1))
    (unit : ∀ e : Fin m,(rs.map (fun p => if p.1.testBit e.val then p.2 else 0)).sum=d) :
    HasReserve G 0 := by
  simp only [checked,Chart.topology,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨nd,cuts⟩,base⟩,cover⟩,mass⟩,odd⟩,score⟩ := ok
  exact finite_rows_reserve G d rs hd valid unique (List.all_eq_true.mpr mass) unit
    (a.indices m) nd (a.shore m n) cuts (a.basis m) base cover odd score

theorem raw_reserve (g d : ℕ) (xs : List ℕ) (a : Chart) (paid : check g d xs)
    (ok : checked (kernelFromPacked g).graph a d (pairs xs)) :
    HasReserve (kernelFromPacked g).graph 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at paid
  obtain ⟨⟨⟨⟨hd,sorted⟩,localOK⟩,unit⟩,_⟩ := paid
  have geo (c : ℕ) (h : c∈xs) := geometry (localOK c h).1
  have small (c : ℕ) (h : c∈xs) : mask c<2^(size g) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (localOK c h).1).2
  apply checked_reserve _ a d (pairs xs) ok hd
  · intro i
    obtain ⟨c,h,eq⟩ := List.mem_map.mp (List.getElem_mem (l:=pairs xs) i.isLt)
    change Circuit _ (decode _ ((pairs xs)[i]).1)
    simp only [Fin.getElem_fin]
    rw [←eq]
    exact (abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp (geo c h))
  · intro i j same
    have count : (pairs xs).length=xs.length := by simp [pairs]
    let u := Fin.cast count i
    let v := Fin.cast count j
    have aligned (i : Fin (pairs xs).length) :
        ((pairs xs)[i]).1=mask xs[Fin.cast count i] := by
      have lt : i.val<xs.length := count ▸ i.isLt
      change ((xs.map (fun c => (mask c,V2C8Raw.weight c)))[i.val]).1 = mask (xs[i.val]'lt)
      rw [List.getElem_map]
    change decode (size g) ((pairs xs)[i]).1=decode (size g) ((pairs xs)[j]).1 at same
    rw [aligned i,aligned j] at same
    have eq : decode (size g) (mask xs[u])=decode (size g) (mask xs[v]) := same
    have nd := distinct_masks sorted
    rw [←List.ofFn_getElem_eq_map xs mask,List.nodup_ofFn] at nd
    exact Fin.ext (congrArg (fun z : Fin xs.length => z.val) (nd (equal_masks (small _ (by simp)) (small _ (by simp)) eq)))
  · intro e
    simpa [pairs,Function.comp_def,total] using unit e.val e.isLt

end DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
