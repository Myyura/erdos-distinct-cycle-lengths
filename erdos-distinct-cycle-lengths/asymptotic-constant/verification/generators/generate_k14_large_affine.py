"""Generate fundamental-cycle bases for the large moving affine graph laws."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

from generate_k14_moving_spectra import ENTRY, SHA256, literal, ordered_edges

OUT = Path(__file__).resolve().parents[2] / "lean" / "DistinctCycleLengths"
ARCHIVE = Path(__file__).resolve().parents[1] / "inputs" / "packing-certificate.zip"
NAMESPACE = "DistinctCycleLengths.V2K14Moving.LargeSpectra"


def basis(edges):
    last = max(max(edge) for edge in edges)
    shores = [1 << i for i in range(1, last+1)]
    for i, (parent, _) in reversed(list(enumerate(edges[:last]))):
        if parent:
            shores[parent-1] |= shores[i]
    chords = []
    for i, (u, v) in enumerate(edges[last:], last):
        path = sum(1 << j for j, side in enumerate(shores) if ((side >> u) ^ (side >> v)) & 1)
        chords.append((i, (1 << i) | path))
    return last, shores, chords


def module(imports, namespace, body):
    lines = ["module", *["public import DistinctCycleLengths."+name for name in imports],
             "", "@[expose] public section", "namespace "+namespace, "", *body,
             "", "end "+namespace, ""]
    return "\n".join(lines)


def emit():
    with ZipFile(ARCHIVE) as z:
        data = z.read(ENTRY)
    if sha256(data).hexdigest() != SHA256:
        raise ValueError("Unexpected moving-row source")
    rows = [ordered_edges(r) if len(r)>21 else None for _,kind,r in json.loads(data) if kind=="g"]
    shapes = sorted({g for g in rows if g}, key=lambda e: (len(e),e))
    indices = {e: i for i,e in enumerate(shapes)}
    for offset in range(0,len(shapes),4):
        body = ["open RawBasis", ""]
        for i, edges in enumerate(shapes[offset:offset+4],offset):
            last, shores, chords = basis(edges)
            body += [f"def data{i} : Shape := ⟨{last}, {literal(edges)},",
                     f"  {literal(shores)}, {literal(chords)}⟩",
                     f"theorem valid{i} : data{i}.checked = true := by decide +kernel",
                     f"theorem unique{i} : (data{i}.basis.map Prod.fst).Nodup := by decide +kernel", ""]
        yield f"V2K14LargeBasis{offset//4:02}", module(["V2RawBasis"],NAMESPACE,body)
    binds = []
    for offset in range(0,len(rows),128):
        source=f"V2K14MovingAffine{offset//128:02}"
        name=f"V2K14LargeRows{offset//128:02}"
        binds.append(name)
        chosen = [(j,indices[e]) for j,e in enumerate(rows[offset:offset+128]) if e]
        imports = [source,"V2RawBasisSound",*sorted({f"V2K14LargeBasis{i//4:02}" for _,i in chosen})]
        body=["open V2MaskGraph V2K14Fixed", ""]
        if offset//128 >= 20:
            body.extend(["set_option maxRecDepth 10000", ""])
        parts=[]
        for k in range(0,len(chosen),6):
            part=f"part{k//6}"
            parts.append(part)
            pairs=[f"({source}.part{j//8}[{j%8}], data{i}.complete valid{i} unique{i})" for j,i in chosen[k:k+6]]
            body += [f"def {part} : List (AffineRow × Spectrum.Verified) := [",
                     "  "+",\n  ".join(pairs)+"]",
                     f"theorem {part}_ok : {part}.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel",""]
        body += ["def bindings : List (AffineRow × Spectrum.Verified) := "+(" ++ ".join(parts) or "[]"),
                 "theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by",
                 "  simp [bindings"+"".join(","+s+"_ok" for s in parts)+"]",
                 f"theorem count : bindings.length = {len(chosen)} := by decide +kernel",
                 "theorem source_rows : bindings.map Prod.fst =",
                 f"    {source}.rows.filter (fun r => 21 < r.edges) := by rfl"]
        yield name, module(imports,NAMESPACE+"."+name,body)
    body=["open V2MaskGraph V2K14Fixed MetricFamily MeasureTheory Finset","",
          "def bindings := "+" ++ ".join(s+".bindings" for s in binds), "",
          "theorem count : bindings.length = "+str(sum(e is not None for e in rows))+" := by",
          "  simp [bindings,"+",".join(s+".count" for s in binds)+"]","",
          "theorem source_rows : bindings.map Prod.fst = rows.filter (fun r => 21 < r.edges) := by",
          "  simp [bindings,rows,"+",".join(s+".source_rows" for s in binds)+"]","",
          "theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by",
          "  simp [bindings,"+",".join(s+".aligned" for s in binds)+"]","",
          "theorem actual_marginals (p : AffineRow × Spectrum.Verified) (member : p ∈ bindings) :",
          "    ∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C) =",
          "      (p.2.data.masks.map (fun w => p.1.band (V2XorCatalogue.decode p.1.edges w))).sum :=",
          "  Spectrum.checked_band_sum (List.all_eq_true.mp aligned p member)"]
    yield "V2K14MovingLargeSpectra", module(["V2K14MovingAffine",*binds],NAMESPACE,body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, content in emit():
        path=OUT/(name+".lean")
        if args.check:
            if content!=path.read_text():
                raise SystemExit(f"Generated source differs: {name}")
        else:
            path.write_text(content)
