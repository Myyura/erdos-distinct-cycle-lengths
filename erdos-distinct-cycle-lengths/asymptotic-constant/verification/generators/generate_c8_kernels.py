"""Generate rational payments for the explicitly tabulated C8 kernel graphs."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import gzip
import importlib
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys
import tempfile
import zipfile

ARCHIVE_DIGESTS = {
    "b86f10c4c193a4e343824d8bb19abf056c7c7b2f54cb27a73758f49924ad9775",
    "df7a81cdc21ccfaaf8936e0b0c32b9a3b9d6eb26da4af7b66f82cfd3dd30fa6d",
}
OUT = Path(__file__).resolve().parents[2] / "lean" / "DistinctCycleLengths"
NS = "DistinctCycleLengths.V2.TwoState.Hull.Kernels"


def rep(x):
    x=F(x)
    return str(x.numerator) if x.denominator==1 else f"({x.numerator}/{x.denominator})"


def qr(p):
    a,b,c,d=map(rep,p)
    return f"(({a},{b}),({c},{d}))"


def module(out,name,imports,body):
    (out/(name+".lean")).write_text("module\n"+"".join(f"public import DistinctCycleLengths.{s}\n" for s in imports)+
        f"\n/-! Generated from the archived C8 kernel certificate. -/\n@[expose] public section\nnamespace {NS}\nnoncomputable section\n"+
        body+f"\nend\nend {NS}\n")


def describe_atoms(source,atoms,G):
    identity=(F(1,2),F(4,3))
    specs={(F(0),)*4:("zero",)}
    for n in range(4):
        for ids in combinations_with_replacement(range(5),n):
            def value(gen):
                a=identity
                for i in ids:
                    a=source.star(a,gen[i])
                return a
            specs[value(G[0])+value(G[1])]=("word",ids)
    for j in range(1,81):
        w=F(j,160)
        h=source.alpha*F(source.UNIT(w.numerator,w.denominator),source.Q)
        specs.setdefault((w,h,w,h),("entropy",))
    assert set(specs)==set(atoms) and len(atoms)==137
    return [specs[p] for p in atoms]


def palette(out,atoms,descriptions):
    names=[]
    for k in range(0,len(atoms),12):
        name=f"V2AtomPalette{k//12:02d}"
        body=""
        for i,p in enumerate(atoms[k:k+12],k):
            body+=f"\ndef atom{i} : QR := {qr(p)}\ntheorem usable{i} : Usable (pairOf atom{i}) := by\n"
            spec=descriptions[i]
            if spec[0]=="zero": body+=f"  rw [show pairOf atom{i} = (fun _ => (0,0)) from funext (fun s => by cases s <;> rfl)]\n  exact real_zero\n"
            elif spec[0]=="word":
                ns="["+",".join(map(str,spec[1]))+"]"
                body+=f"  rw [show pairOf atom{i} = (fun s => rationalWord s {ns}) from funext (fun s => by cases s <;> decide +kernel)]\n  exact real_word _\n"
            else:
                w,h=p[:2]
                sh=0
                while 2**sh*w<1: sh+=1
                body+=f"  have e : pairOf atom{i} = (fun _ => ({rep(w)},{rep(h)})) := funext (fun s => by cases s <;> rfl)\n  rw [e]; exact entropy_test_sound (shift := {sh}) (by decide +kernel)\n"
        module(out,name,["V2KernelTable"],body);names.append(name)
    body="\ndef lookup : ℕ → QR\n"+"".join(f"  | {i} => atom{i}\n" for i in range(len(atoms)))+"  | _ => atom0\n"
    body+="set_option maxRecDepth 32000 in\ntheorem lookup_valid : ∀ i, Usable (pairOf (lookup i))\n"
    body+="".join(f"  | {i} => usable{i}\n" for i in range(len(atoms)))+f"  | _n+{len(atoms)} => usable0\n"
    module(out,"V2AtomPalette",names,body)


def mixture(atoms,weights):
    active=[(i,z) for i,z in weights.items() if z]
    assert all(z>0 for i,z in active) and sum(z for _,z in active)==1
    result=[sum(z*atoms[i][t] for i,z in active) for t in range(4)]
    i,m=active[-1];code=f"(.atom {i})"
    for i,z in reversed(active[:-1]):
        m+=z;code=f"(.blend {rep(z/m)} (.atom {i}) {code})"
    return code,result


def walk(es,mask):
    ids=[i for i in range(len(es)) if mask>>i&1]
    graph=defaultdict(list)
    for i in ids:
        a,b=es[i];graph[a].append((i,b));graph[b].append((i,a))
    assert all(len(q)==2 for q in graph.values())
    root=min(graph);v=root;used=set();route=[]
    while len(used)<len(ids):
        e,w=next((e,w) for e,w in graph[v] if e not in used)
        route.append((e,w));used.add(e);v=w
    assert v==root
    return ids,root,route


def order_module(out, index, groups, dependencies, items, m, n):
    name = f"V2KernelKeys{index:04d}"
    body = ""
    for group_index, group in enumerate(groups):
        rows = items[group_index * 12:(group_index + 1) * 12]
        masks = [sum(2 ** edge for edge in edges) for edges, *_ in rows]
        numbers = ",".join(map(str, masks))
        body += (
            f"theorem {group}_keys : List.map (fun r : KRow {m} {n} => "
            f"edgeKey r.edges) {group} = [{numbers}] := by decide +kernel\n"
        )
    module(out, name, ["V2KernelOrder", *dependencies], body)
    return name


def batched_graph(out,index,es,items,n,m):
    name=f"V2PaidKernel{index:04d}"
    graph=f"V2KernelGraph{index:04d}"
    module(out,graph,["V2AtomPalette","V2KernelBatches"],
           f"def g{index} : Mesh.Edges {m} {n} := fun i => #v["+",".join(f"({a},{b})" for a,b in es)+"][i]\n")
    deps=[]
    groups=[]
    items.sort(key=lambda row: sum(2**e for e in row[0]))
    for off in range(0,len(items),12):
        body=""
        chunk=items[off:off+12]
        part=off//12
        group=f"ks{index}_{part}"
        cert=f"V2KernelGroup{index:04d}_{part:02d}"
        groups.append(group)
        deps.append(cert)
        for i,(ids,v,steps,code,prices) in enumerate(chunk,off):
            body+=f"def r{index}_{i} : KRow {m} {n} := ⟨"+"{"+",".join(map(str,ids))+"}"+f",{v},["+",".join(f"({e},{w})" for e,w in steps)+f"],{code},{qr(prices)}⟩\n"
        body+=f"def {group} : List (KRow {m} {n}) := ["+",".join(f"r{index}_{i}" for i in range(off,off+len(chunk)))+"]\n"
        checks="set_option maxRecDepth 64000 in\nset_option maxHeartbeats 8000000 in\n"
        body+=checks+f"theorem {group}_valid : {group}.all (KRow.valid g{index} lookup) = true := by decide +kernel\n"
        weights=[[sum(row[4][2*s] for row in chunk if e in row[0]) for e in range(m)] for s in range(2)]
        hei=[sum(row[4][2*s+1] for row in chunk) for s in range(2)]
        body+=f"def {group}_weight (s : Fin 2) (e : Fin {m}) : ℚ := if s=0 then #v["+",".join(map(rep,weights[0]))+"][e] else #v["+",".join(map(rep,weights[1]))+"][e]\n"
        body+=f"def {group}_height (s : Fin 2) : ℚ := if s=0 then {rep(hei[0])} else {rep(hei[1])}\n"
        body+=checks+f"theorem {group}_loads : ∀ s e, listLoad {group} s e = {group}_weight s e := by decide +kernel\n"
        body+=checks+f"theorem {group}_heights : ∀ s, listHeight {group} s = {group}_height s := by decide +kernel\n"
        module(out,cert,[graph],body)
    body=f"def rows{index} : List (KRow {m} {n}) := "+" ++ ".join(groups)+"\n"
    body+="set_option maxRecDepth 64000 in\nset_option maxHeartbeats 8000000 in\n"
    body+=f"theorem graph{index}_paid : Coverage g{index} stateMass kernelPaying := by\n  apply batched_payment g{index} lookup lookup_valid rows{index}\n"
    body+=f"  · simp [rows{index},"+",".join(g+"_valid" for g in groups)+"]\n"
    if len(items) > 200:
        key_module = order_module(out, index, groups, deps, items, m, n)
        deps = [key_module]
        key_facts = ",".join(f"{group}_keys" for group in groups)
        body += (
            f"  · apply ordered_keys\n"
            f"    simp only [rows{index},List.map_append,{key_facts}]\n"
            f"    decide +kernel\n"
        )
    else:
        body += "  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)\n"
    body+=f"  · simp only [rows{index},listLoad_append,"+",".join(g+"_loads" for g in groups)+"]\n    decide +kernel\n"
    body+=f"  · simp only [rows{index},listHeight_append,"+",".join(g+"_heights" for g in groups)+"]\n    decide +kernel\n"
    module(out,name,deps,body)
    return name


def graphs(out,atoms,explicit):
    modules=[]
    for index,es,rows,initial,extras in explicit:
        n=1+max(max(e) for e in es);m=len(es)
        weights=[defaultdict(F,{k:F(1)}) for k in initial]
        for i,k,s in extras:
            weights[i][k]+=F(s);weights[i][initial[i]]-=F(s)
        items=[(*walk(es,mask),*mixture(atoms,probs)) for mask,probs in zip(rows,weights)]
        if len(items)>32:
            modules.append(batched_graph(out,index,es,items,n,m))
            continue
        name=f"V2PaidKernel{index:04d}"
        body=f"\ndef g{index} : Mesh.Edges {m} {n} := fun i => #v["+",".join(f"({a},{b})" for a,b in es)+"][i]\n"
        for i,(mask,probs) in enumerate(zip(rows,weights)):
            ids,v,steps=walk(es,mask);code,prices=mixture(atoms,probs)
            body+=f"def r{index}_{i} : KRow {m} {n} := ⟨"+"{"+",".join(map(str,ids))+"}"+f",{v},["+",".join(f"({e},{w})" for e,w in steps)+f"],{code},{qr(prices)}⟩\n"
        body+=f"def rows{index} : Fin {len(rows)} → KRow {m} {n} := fun i => #v["+",".join(f"r{index}_{i}" for i in range(len(rows)))+"][i]\n"
        body+="set_option maxRecDepth 64000 in\nset_option maxHeartbeats 8000000 in\n"
        body+=f"theorem graph{index}_paid : Coverage g{index} stateMass kernelPaying :=\n  physical_table g{index} lookup lookup_valid rows{index}\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
        module(out,name,["V2AtomPalette"],body);modules.append(name)
    explicit_rows = []
    for index, edges, *_ in explicit:
        num_vertices = 1 + max(max(edge) for edge in edges)
        explicit_rows.append(
            f"  ({index},⟨⟨{len(edges)},{num_vertices},g{index}⟩,graph{index}_paid⟩)"
        )
    body = (
        "/-- Each entry stores its archive row number, physical graph, and checked payment. -/\n"
        f"def explicitRows : Vector (ℕ × {{d : KernelDiagram // d.paid}}) {len(explicit_rows)} := #v[\n"
        + ",\n".join(explicit_rows) + "]\n"
    )
    module(out, "V2ExplicitKernels", [*modules, "V2KernelCatalogueReduction"], body)


def extract(archive):
    if sha256(archive.read_bytes()).hexdigest() not in ARCHIVE_DIGESTS:
        raise ValueError("unexpected C8 archive")
    with tempfile.TemporaryDirectory() as temp:
        with zipfile.ZipFile(archive) as z: z.extractall(temp)
        sys.path.insert(0,str(Path(temp)/"two-state-certificate"))
        source=importlib.import_module("two_state")
        _,G,_=source.config()
        atoms=source.make2(G)
        table=source.records()
        records=[[i,table[i][0],[w[0] for w in table[i][2]],initial,extras]
                 for i,initial,extras in json.loads((source.BASE/"weights.json").read_text())]
        return dict(atoms=[[str(q) for q in p] for p in atoms],descriptions=describe_atoms(source,atoms,G),records=records)


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path,nargs="?",default=Path(__file__).resolve().parents[1]/"inputs"/"c8-explicit.json.gz")
    cli.add_argument("--out",type=Path,default=OUT)
    cli.add_argument("--freeze",type=Path,help="write the compact inputs from the original archive")
    args=cli.parse_args()
    if args.source.suffix==".zip":
        data=extract(args.source)
        raw=json.dumps(data,separators=(",",":")).encode()
    else:
        raw=gzip.decompress(args.source.read_bytes())
        data=json.loads(raw)
    if sha256(raw).hexdigest()!="12a8d6d2a80a11679ea7358042c5181201d193e8c4fa7fa6df18438361b1b83a":
        raise ValueError("unexpected compact C8 inputs")
    if args.freeze:
        args.freeze.write_bytes(gzip.compress(raw,mtime=0))
    atoms=[tuple(map(F,p)) for p in data["atoms"]]
    palette(args.out,atoms,data["descriptions"])
    graphs(args.out,atoms,data["records"])
