"""Bind every native fixed polynomial and moving ceiling to the refined Bernstein table."""

import argparse
import sys
import tempfile
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
from generate_residual_packing import ARCHIVE, CHUNK, DIGEST, OUT, pieces

NS = "DistinctCycleLengths.V2K14.Ledger.FixedProfile"


def generate(profiles):
    if len(profiles)!=49280:
        raise ValueError("Unexpected number of refined Bernstein pieces")
    names=[]
    for offset in range(0,len(profiles),CHUNK):
        j=offset//CHUNK
        name=f"V2K14FixedFine{j:02}"
        names.append(name)
        rows=profiles[offset:offset+CHUNK]
        body=["module","public import DistinctCycleLengths.V2K14FixedFineData",
              f"public import DistinctCycleLengths.CurrentResidualData{j:02}","",
              "/-! Original upward-rounded fixed coefficients and moving register on each fine interval. -/",
              "@[expose] public section",f"namespace {NS}","open CurrentResidual","",
              "set_option maxRecDepth 20000","set_option maxHeartbeats 0","",
              f"def fine{j} : List FineRow := [",",\n".join("  ⟨"+",".join(map(str,r))+"⟩"for r in rows)+"]","",
              f"def bound{j} := rows{j}.zip fine{j}",
              f"theorem rowsBound{j} : bound{j}.map Prod.fst = rows{j} := List.map_fst_zip (by decide +kernel)",
              f"theorem checkedBound{j} : bound{j}.all (fun p => p.2.good p.1) = true := by decide +kernel",
              "",f"end {NS}",""]
        yield name,"\n".join(body)
    n=len(names)
    body=["module","public import DistinctCycleLengths.CurrentResidualData",
          *["public import DistinctCycleLengths."+s for s in names],"",
          "/-! All 49,280 refined certificate intervals, in their original order. -/",
          "@[expose] public section",f"namespace {NS}","open CurrentResidual","",
          "set_option maxRecDepth 10000", "set_option maxHeartbeats 0","",
          "def fineCatalogue := "+" ++ ".join(f"bound{j}"for j in range(n)),"",
          "theorem fine_layout : fineCatalogue.map Prod.fst = certificate := by",
          "  simp only [fineCatalogue,List.map_append,certificate,"+",".join(f"rowsBound{j}"for j in range(n))+"]","",
          "theorem fine_checks : fineCatalogue.all (fun p => p.2.good p.1) = true := by",
          "  simp [fineCatalogue,"+",".join(f"checkedBound{j}"for j in range(n))+"]","",f"end {NS}",""]
    yield "V2K14FixedFineCatalogue","\n".join(body)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    a=parser.parse_args()
    if sha256(ARCHIVE.read_bytes()).hexdigest()!=DIGEST:
        raise ValueError("Unexpected packing archive")
    with tempfile.TemporaryDirectory()as tmp:
        with ZipFile(ARCHIVE)as z:
            z.extractall(tmp)
        sys.path.insert(0,str(Path(tmp)/"packing-certificate"))
        import fixed
        import moving
        profiles=[raw for _,raw in pieces(fixed,moving,with_profiles=True)]
    for name,text in generate(profiles):
        path=OUT/(name+".lean")
        if a.check:
            if path.read_text()!=text:
                raise SystemExit(f"Reproducibility mismatch: {path}")
        else:
            path.write_text(text)


if __name__=="__main__":
    main()
