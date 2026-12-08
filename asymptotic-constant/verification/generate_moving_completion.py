"""Rebuild the completion using only the 3,150 moving graph laws."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import floor,ceil
from pathlib import Path
from zipfile import ZipFile

from generate_residual_packing import ARCHIVE, DIGEST, OUT, SCALE, contribution, moving_loads
import sys
import tempfile


def pieces(directory):
    sys.path.insert(0,str(directory))
    import fixed
    import moving
    loads = moving_loads(directory/"moving-rows.json", moving, fixed.JFINAL)
    knots = {i*moving.u for i in range(fixed.JFINAL+1)}
    knots.update(Fraction(2*i,3) for i in range(2,50) if Fraction(2*i,3) < fixed.T)
    knots.update([Fraction(4,3),Fraction(403,300)])
    cuts = sorted(knots)
    result = []
    for a,b in zip(cuts,cuts[1:]):
        i = floor(a/moving.u)
        lo,hi = ceil(a*SCALE),floor(b*SCALE)
        val = SCALE - loads[i]*(SCALE//moving.Q)
        if val<0 or lo>=hi:
            raise ValueError("Invalid moving-only residual")
        result.append(((lo,hi,val,val,val,max(0,floor(3*(a+b)/4)-1)), (i,loads[i])))
    # Fill the short reservoir completely. For long intervals the credit and
    # demand are linear in the common Bernstein control, so spending the
    # finite budget in decreasing credit per unit demand is feasible.
    allowance=sum(contribution(r)[2] for r,_ in result)
    accepted={}
    long=[]
    for ix,(r,_) in enumerate(result):
        cr,de,_=contribution(r)
        if de==0:
            accepted[ix]=r
        elif cr>0:
            long.append((Fraction(cr,de),ix,de))
    for _,ix,de in sorted(long,reverse=True):
        if not allowance:
            break
        row=result[ix][0]
        amount=min(row[2],allowance*row[2]//de)
        if amount:
            replacement=(row[0],row[1],amount,amount,amount,row[5])
            allowance-=contribution(replacement)[1]
            accepted[ix]=replacement
    for ix,row in sorted(accepted.items()):
        yield row,result[ix][1]


def module(imports,body):
    return "\n".join(["module",*["public import DistinctCycleLengths."+m for m in imports],"",
        "@[expose] public section","namespace DistinctCycleLengths.V2K14.Ledger.MovingCompletion",
        "open CurrentResidual FixedProfile","set_option maxRecDepth 13000","",*body,"",
        "end DistinctCycleLengths.V2K14.Ledger.MovingCompletion",""])


def generate(items):
    names=[];last=0;sums=[0,0,0]
    for k in range(0,len(items),384):
        block=items[k:k+384];j=k//384;tag=f'{j:02}';name="V2K14MovingCompletion"+tag
        names.append(name)
        total=list(map(sum,zip(*(contribution(r) for r,_ in block))))
        sums=[a+b for a,b in zip(sums,total)]
        b=[f'def data{tag} : List (CurrentResidual.Row × FineRow) := [',
           ',\n'.join('  (⟨'+','.join(map(str,r))+'⟩,⟨'+f'{i},{load},0,0,0⟩)' for r,(i,load) in block)+']',
           f'def rs{tag} := data{tag}.map Prod.fst',
           f'theorem good{tag} : data{tag}.all (fun p => p.2.good p.1) := by decide +kernel',
           f'theorem valid{tag} : rs{tag}.all (fun r => decide r.Valid) := by decide +kernel',
           f'theorem order{tag} : orderedCheck {last} rs{tag} {block[-1][0][1]} := by decide +kernel',
           f'theorem sum{tag} : totals rs{tag} = ⟨'+','.join(map(str,total))+'⟩ := by decide +kernel']
        yield name,module(['V2K14FixedFineData'],b)
        last=block[-1][0][1]
    tags=[f'{i:02}' for i in range(len(names))]
    b=['def data := '+' ++ '.join('data'+t for t in tags),
       'def rs := '+' ++ '.join('rs'+t for t in tags),
       'theorem layout : data.map Prod.fst = rs := by simp only [data,rs,List.map_append,'+
          ','.join('rs'+t for t in tags)+']',
       'theorem good : data.all (fun p => p.2.good p.1) := by simp only [data,List.all_append,'+
          ','.join('good'+t for t in tags)+',Bool.and_self]',
       'theorem valid : rs.all (fun r => decide r.Valid) := by simp only [rs,List.all_append,'+
          ','.join('valid'+t for t in tags)+',Bool.and_self]',
       'theorem numeric : totals rs = ⟨'+','.join(map(str,sums))+'⟩ := by',
       '  simp only [rs,totals_append,'+','.join('sum'+t for t in tags)+']','  decide +kernel',
       f'theorem order : orderedCheck 0 rs {last} := by','  unfold rs',
       *['  apply ordered_append _ order'+t for t in reversed(tags[1:])],'  exact order00']
    yield 'V2K14MovingCompletionData',module(names,b)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if sha256(ARCHIVE.read_bytes()).hexdigest()!=DIGEST:
        raise SystemExit('The original packing archive differs')
    with tempfile.TemporaryDirectory() as tmp,ZipFile(ARCHIVE) as z:
        z.extractall(tmp)
        for n,s in generate(list(pieces(Path(tmp)/'packing-certificate'))):
            path=OUT/(n+'.lean')
            if args.check:
                if path.read_text()!=s:
                    raise SystemExit('Different moving-only completion: '+n)
            else:
                path.write_text(s)
