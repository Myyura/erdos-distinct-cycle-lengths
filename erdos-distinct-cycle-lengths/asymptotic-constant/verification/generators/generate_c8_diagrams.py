"""Rebuild the numbered physical graphs of the 8,000 diagonal catalogue rows."""
import argparse
import base64
import gzip
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import zipfile
import zlib

HERE = Path(__file__).resolve().parents[1]
SOURCE_SHA = "fe6ca3b58ec3e93015f7a37cbf38b4871932cc4fcd244d1c21d4fac8939ec29a"
COMPACT_SHA = "12a8d6d2a80a11679ea7358042c5181201d193e8c4fa7fa6df18438361b1b83a"
WIDTH = 49
BLOCK = 100


def low_rank_rows(archive):
    with zipfile.ZipFile(archive) as bundle:
        replay = bundle.read("two-state-certificate/kernel-replay.pyz")
    with zipfile.ZipFile(BytesIO(replay)) as inner:
        source = inner.read("raw/" + SOURCE_SHA)
    if sha256(source).hexdigest() != SOURCE_SHA:
        raise ValueError("unexpected rank-three through rank-eight catalogue source")
    encoded = source.split(b'EMBEDDED=b"""', 1)[1].split(b'"""', 1)[0]
    rows = json.loads(zlib.decompress(base64.b85decode(encoded)))
    if len(rows) != 8032:
        raise ValueError("unexpected number of low-rank kernel records")
    return rows


def catalogue_partition(archive, explicit):
    rows = low_rank_rows(archive)
    compact = gzip.decompress(explicit.read_bytes())
    if sha256(compact).hexdigest() != COMPACT_SHA:
        raise ValueError("unexpected explicit mixtures or number of catalogue rows")
    exceptions = {entry[0] for entry in json.loads(compact)["records"]}
    graphs = [(i, entry) for i, entry in enumerate(rows) if i not in exceptions]
    if len(exceptions) != 36 or len(graphs) != 8000:
        raise ValueError("incorrect partition of rows")
    return graphs


def encode(index, edges):
    order = 1 + max(max(edge) for edge in edges)
    if not 1 <= order <= 16 or len(edges) > 21:
        raise ValueError("catalogue row outside the specified physical dimensions")
    digits = "".join(f"{u:x}{v:x}" for u, v in edges)
    row = f"{index:04x}{order-1:x}{len(edges):02x}" + digits
    row = row.ljust(WIDTH, "0")
    if int(row[:4], 16) != index or int(row[4], 16)+1 != order:
        raise ValueError("invalid catalogue metadata")
    restored = [[int(row[7+2*j], 16), int(row[8+2*j], 16)]
                for j in range(int(row[5:7], 16))]
    if len(row) != WIDTH or restored != edges:
        raise ValueError("physical edges changed during encoding")
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?", default=HERE / "inputs/two-state-certificate.zip")
    parser.add_argument("--out", type=Path, default=HERE.parent / "lean/DistinctCycleLengths/V2DiagonalDiagramData.lean")
    args = parser.parse_args()
    graphs = catalogue_partition(args.archive, HERE / "inputs/c8-explicit.json.gz")
    rows = [encode(i, entry[0]) for i, entry in graphs]
    blocks = []
    names = []
    for start in range(0, len(rows), BLOCK):
        name = f"diagonalBlock{start // BLOCK:02d}"
        names.append(name)
        numbers = [str(int(row[::-1], 16)) for row in rows[start:start + BLOCK]]
        blocks.append(f"def {name} : Vector ℕ 100 := #v[\n  " + ",\n  ".join(numbers) + "]\n")
    args.out.write_text(
        "module\npublic import Mathlib.Data.Vector.Basic\n\n"
        "/-! Fixed-width hexadecimal records of the diagonal C8 graphs. "
        "Each record stores the\noriginal row index, order minus one, size, and ordered endpoint pairs. -/\n"
        "@[expose] public section\nnamespace DistinctCycleLengths.V2.TwoState.Hull.Kernels\n"
        + "\n".join(blocks)
        + "\ndef diagonalBlock : ℕ → Vector ℕ 100\n"
        + "\n".join(f"  | {index} => {name}" for index, name in enumerate(names[:-1]))
        + f"\n  | _ => {names[-1]}\n"
        + "end DistinctCycleLengths.V2.TwoState.Hull.Kernels\n"
    )


if __name__ == "__main__":
    main()
