"""Verify nonconstant cycle projections on the product and tilted fixed charts."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from zipfile import ZipFile

from generate_k14_fixed_affine import HERE, ENTRY, SHA256, tree_layout
from generate_k14_sphere_brackets import certificate


def charts():
    archive = HERE.parent.parent / "verification/inputs/packing-certificate.zip"
    with ZipFile(archive) as z:
        data = z.read(ENTRY)
    if sha256(data).hexdigest() != SHA256:
        raise ValueError("The original fixed graph data differ")
    products, tilted = [], []
    for _, kind, row in json.loads(data):
        if kind == "dilation" or row["kind"] not in (
            "box3_edges", "product_sphere2_edges", "tilted_sphere2_edges"
        ):
            continue
        coords = [list(map(Fraction, e[2:])) for e in row["edges"]]
        den = lcm(*(q.denominator for entry in coords for q in entry))
        edges = [(e[0], e[1], v[0], v[0]) for e, v in zip(row["edges"], coords)]
        tree, chords, labels = tree_layout(row["vertices"], edges)
        ordering = [k for k, _ in tree] + chords
        layout = [(parent, j + 1) for j, (_, parent) in enumerate(tree)]
        layout.extend((labels[edges[j][0]], labels[edges[j][1]]) for j in chords)
        shifts = [tuple(int(x*den) for x in coords[i][1:]) for i in ordering]
        (tilted if row["kind"] == "tilted_sphere2_edges" else products).append((layout, shifts))
    if len(products) != 6 or len(tilted) != 1:
        raise ValueError("Expected six product laws and one tilted law")
    return products + tilted


def generate():
    out = ["module", "public import DistinctCycleLengths.V2K14FixedProducts",
           "public import DistinctCycleLengths.V2K14FixedTilt",
           "public import DistinctCycleLengths.V2K14SphereCirculation", "",
           "/-! Every cycle on the six product charts and the tilted sphere has",
           "a nonzero resultant shift. The checks include all binary circulations. -/",
           "@[expose] public section", "namespace DistinctCycleLengths.V2K14Fixed.ProductRow.Data",
           "open SphereRow", "set_option maxRecDepth 20000","set_option maxHeartbeats 6000000", "",
           "def asShifts (r : ProductRow) : SphereRow := ⟨r.base,r.shape.dim,r.shifts⟩",""]
    for i, (edges, shifts) in enumerate(charts()):
        name = f"pseudo{i:02}"
        src = "tiltedRow.sphere" if i == 6 else f"asShifts productRow{i:02}"
        out.append(f"abbrev {name} : SphereRow := {src}\n")
        out.append(certificate(i, edges, shifts).replace(f"sphereRow{i:02}",name))
    out.extend(["theorem tilted_nonzero (C) (h : C ∈ Mesh.cycles tiltedRow.base.graph) :",
                "    0 < tiltedRow.sphere.shiftSquare C := positive06 C h", "",
                "theorem products_nonzero (r : ProductRow) (hr : r ∈ productRows) (C)",
                "    (hc : C ∈ Mesh.cycles r.base.graph) : 0 < (asShifts r).shiftSquare C := by",
                "  simp only [productRows,List.mem_cons,List.not_mem_nil,or_false] at hr",
                "  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl"])
    out.extend(f"  · exact positive{i:02} C hc" for i in range(6))
    out.extend(["","end DistinctCycleLengths.V2K14Fixed.ProductRow.Data",""])
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    p = HERE / "V2K14ProductRadii.lean"
    body = generate()
    if args.check:
        if p.read_text() != body:
            raise SystemExit("The product radius certificates differ")
    else:
        p.write_text(body)
