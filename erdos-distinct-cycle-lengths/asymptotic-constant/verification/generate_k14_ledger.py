"""Reconstruct the K14 rounded accounting tables from the archived graph laws."""
import argparse
from fractions import Fraction
import hashlib
import importlib
import json
from math import ceil, floor
from pathlib import Path
import sys
import tempfile
import zipfile

ARCHIVE_DIGESTS = {
    "5e1a98df2d05ae433db8150a68e04ad32819e843ed70bf8ee92210246bd9be1a",
    "3f437f3de27fa3d4232268dfbc14360d0df9e55908fe528a341a195db72f4b14",
}
FIELD_HASH = "3bffe8c0d794a26e727102f21fc7c5724ecce39511581c9bc2d64285c8267499"
SCALE = 10**23
OUT = Path(__file__).resolve().parents[1] / "lean" / "DistinctCycleLengths"


def balances(archive):
    if hashlib.sha256(archive.read_bytes()).hexdigest() not in ARCHIVE_DIGESTS:
        raise ValueError("unrecognized packing archive")
    with tempfile.TemporaryDirectory() as temp:
        with zipfile.ZipFile(archive) as z:
            z.extractall(temp)
        source = Path(temp) / "packing-certificate"
        sys.path.insert(0,str(source))
        fixed = importlib.import_module("fixed")
        moving = importlib.import_module("moving")
        base = fixed.go()
        fields = ['start','cap','q','Ubefore','Xbefore','T','params','coef']
        raw = json.dumps([base[k] for k in fields],separators=(",",":")).encode("ascii")
        if hashlib.sha256(raw).hexdigest()!=FIELD_HASH:
            raise ValueError("fixed density reconstruction differs from the archived certificate")
        available = [v*SCALE//base["q"] for v in base["cap"]]
        delta = [0]*(len(available)+1)
        totals = []
        for mass,kind,shape in json.loads((source/"moving-rows.json").read_text()):
            m = Fraction(mass)
            r,c,bands = moving.graph(shape) if kind=="g" else moving.tetr(shape)
            head = fee = demand = 0
            for (a,b),count in bands.items():
                density=m*count/(moving.u*(b-a))
                charge=ceil(SCALE*density)
                delta[a]+=charge
                delta[b]-=charge
                head+=ceil(SCALE*density*max(0,min(moving.u*b,Fraction(4,3)+Fraction(1,100))-max(moving.u*a,Fraction(4,3))))
                fee+=count*moving.costD(a,b)
                demand+=count*moving.costH(a,b)
            totals.append((sum(bands.values()),floor(SCALE*m*(2*r-c-fee)),head,floor(SCALE*m*demand)))
        return available,delta,totals,{k:str(base[k]) for k in ('start','Xbefore','Ubefore')}


def quote(x):
    v=Fraction(x)
    return str(v.numerator) if v.denominator==1 else f"({v.numerator}/{v.denominator})"


def emit(data, out):
    caps,delta,rows,base=data
    start="@[expose] public section\nnamespace DistinctCycleLengths.V2K14.Ledger\n"
    end="\nend DistinctCycleLengths.V2K14.Ledger\n"
    def write(n,s): (out/(n+".lean")).write_text(s)
    names=[]
    cells=[]
    cur=0
    for offset in range(0,len(caps),256):
        n=f"V2K14LedgerCells{offset//256:02d}"
        chunk=list(zip(delta[offset:offset+256],caps[offset:offset+256]))
        before=cur
        for d,c in chunk:
            cur+=d
            assert 0<=cur<=c-19685128160025
        s=f"def cells{offset//256} : List (ℤ × ℤ) := [\n  "+",\n  ".join(f"({d},{c})" for d,c in chunk)+"]\n"
        s+=f"theorem cellsOK{offset//256} : Scan {before} cells{offset//256} {cur} := by decide +kernel\n"
        names.append(n); cells.append(f"cells{offset//256}");write(n,"module\npublic import DistinctCycleLengths.V2K14Ledger\n\n"+start+s+end)
    assert cur+delta[-1]==0
    rownames=[]
    subtotal=[0]*4
    for offset in range(0,len(rows),128):
        n=f"V2K14LedgerRows{offset//128:02d}"
        rs=rows[offset:offset+128]
        sums=list(map(sum,zip(*rs)))
        subtotal=[a+b for a,b in zip(subtotal,sums)]
        rn=f"ledgerRows{offset//128}"
        val=lambda s:"⟨"+",".join(map(str,s))+"⟩"
        s=f"def {rn} : List Totals := [\n  "+",\n  ".join(val(r) for r in rs)+"]\n"
        s+=f"theorem sumRows{offset//128} : total {rn} = {val(sums)} := by decide +kernel\n"
        s+=f"theorem countRows{offset//128} : {rn}.length = {len(rs)} := by decide +kernel\n"
        names.append(n);rownames.append(rn);write(n,"module\npublic import DistinctCycleLengths.V2K14Ledger\n\n"+start+s+end)
    allsrc="module\n"+"".join(f"public import DistinctCycleLengths.{n}\n" for n in names)+"\n"+start
    allsrc+="def cells : List (ℤ × ℤ) := "+ " ++ ".join(cells)+"\n"
    allsrc+=f"theorem combined_cells : Scan 0 cells {cur} := by\n  unfold cells\n  "+"\n  ".join(["apply scan_append _ cellsOK"+str(i) for i in reversed(range(1,len(cells)))]+["exact cellsOK0"])+"\n"
    allsrc+=f"theorem final_event : ({cur}:ℤ) + ({delta[-1]}) = 0 := by decide\n"
    allsrc+="def rows : List Totals := "+" ++ ".join(rownames)+"\n"
    allsrc+=f"theorem combined_rows : total rows = {val(subtotal)} := by\n  simp only [rows,total_append,"+",".join("sumRows"+str(i) for i in range(len(rownames)))+"]\n  decide +kernel\n"
    allsrc+=f"theorem row_count : rows.length = {len(rows)} := by\n  simp [rows,"+",".join("countRows"+str(i) for i in range(len(rownames)))+"]\n"
    allsrc+="def baseProfit : ℚ := "+quote(base["start"])+"\ndef baseShort : ℚ := "+quote(base["Xbefore"])+"\ndef baseDemand : ℚ := "+quote(base["Ubefore"])+"\n"
    allsrc+="theorem certified_totals : (total rows).roles = 937833 ∧ baseProfit + (total rows).profit/10^23 = target ∧ baseShort - (total rows).head/10^23 = 1/100 ∧ baseDemand - (total rows).demand/10^23 = 5659098128144784867/50000000000000000000000 := by\n  rw [combined_rows]; decide +kernel\n"
    write("V2K14CertifiedLedger",allsrc+end)


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive",type=Path)
    cli.add_argument("--out",type=Path,default=OUT)
    args=cli.parse_args()
    emit(balances(args.archive),args.out)
