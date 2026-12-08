module
public import DistinctCycleLengths.CertificateGraphs
public import DistinctCycleLengths.MeshSubdivisionBlock

/-! Short certificates of connectedness for the five templates and the
link from canonical cycle traces to labelled edge cardinalities. -/
@[expose] public section
namespace DistinctCycleLengths.Certificate
open Finset Shape
private def depth (g : Shape) (v : Fin g.order) : ℕ :=
  match g with
  | cube => [0,1,1,2,1,2,2,3][v.val]!
  | petersen => [0,2,2,2,2,2,2,1,1,1][v.val]!
  | _ => if v.val = 0 then 0 else 1

set_option maxRecDepth 4000 in
private theorem downhill (g : Shape) (v : Fin g.order) : v.val = 0 ∨
    ∃ e, ((labelled g e).1 = v ∧ depth g (labelled g e).2 < depth g v) ∨
         ((labelled g e).2 = v ∧ depth g (labelled g e).1 < depth g v) := by
  revert v
  cases g <;> decide +kernel

theorem template_connected (g : Shape) : Mesh.connectedOn (labelled g) univ univ = true := by
  apply (Mesh.Subdivision.cut_iff_vertex _ _).mpr
  let root : Fin g.order := ⟨0,order_pos g⟩
  refine ⟨⟨root,mem_univ _⟩,?_⟩
  intro c agree v _ w _
  have constant (v : Fin g.order) : c v = c root := by
    induction v using (measure (depth g)).wf.induction with
    | h v ih =>
      rcases downhill g v with hz|⟨e,⟨eq,lo⟩|⟨eq,lo⟩⟩
      · exact congrArg c (Fin.ext hz)
      · subst v
        exact (agree _ trivial (mem_univ _) (mem_univ _)).trans (ih _ lo)
      · subst v
        exact (agree _ trivial (mem_univ _) (mem_univ _)).symm.trans (ih _ lo)
  exact (constant v).trans (constant w).symm

theorem template_cycles (g : Shape) : Mesh.cycles (labelled g) = traceCycles g := by
  cases g
  exacts [triangle_edge_sets,dipole_edge_sets,tetrahedron_edge_sets,cube_edge_sets,petersen_edge_sets]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem trace_lengths (g : Shape) : (walks g).all (fun w =>
    (traceEdges g w.2).card == w.2.length &&
    lengthUnits g w.2.length * g.edges.length == 60 * w.2.length * g.rank) = true := by
  cases g <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem trace_labels_nodup (g : Shape) : ((walks g).map (fun w => traceEdges g w.2)).Nodup := by
  cases g <;> decide +kernel

end DistinctCycleLengths.Certificate
